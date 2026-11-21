module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmpmpppmpHm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((60287/500000),(661487/1000000)), ((423/4000),(201211/500000)), ((135501/250000),(876983/1000000)), ((151523/250000),(907/1000)), ((123409/250000),(807341/1000000)), ((619793/1000000),(1)), ((40897/125000),(84779/125000)), ((60293/500000),(11023/40000)), ((149259/250000),(55109/62500)), ((91907/250000),(78497/100000)), ((423/4000),(308961/500000)), ((46277/125000),(852991/1000000)), ((207809/250000),(1)), ((4823/40000),(31013/62500))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (1,3,6) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) false,
   Bracket.fact (1,5,6) false, Bracket.fact (3,5,6) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,6,7) true, Bracket.fact (4,6,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (6,7,9) false, Bracket.fact (6,8,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,8) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) true, Bracket.fact (1,6,8) true,
   Bracket.fact (3,6,7) false, Bracket.fact (3,6,8) false, Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(1395674509/1953125000)⟩, ⟨areaIndex (3,4,9),false,(4139123607/10000000000)⟩, ⟨areaIndex (3,4,6),false,(63859189547/125000000000)⟩,
   ⟨areaIndex (2,5,9),false,(11358480013/15625000000)⟩, ⟨areaIndex (2,4,9),false,(941399587/1953125000)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(31366611/62500000)⟩, ⟨areaIndex (1,5,9),false,(236680999/250000000)⟩, ⟨areaIndex (1,4,9),false,(16949612911/20000000000)⟩,
   ⟨areaIndex (1,3,5),false,(3960661/4000000)⟩, ⟨areaIndex (1,3,4),false,(82394424811/125000000000)⟩, ⟨areaIndex (1,2,9),false,(23918249029/62500000000)⟩,
   ⟨areaIndex (1,2,5),false,(771233/1000000)⟩, ⟨areaIndex (1,2,4),false,(771233/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(219856376591/250000000000)⟩, ⟨areaIndex (0,4,6),false,(666281903257/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(31457/40000)⟩,
   ⟨areaIndex (0,3,6),false,(88426971627/125000000000)⟩, ⟨areaIndex (0,3,5),false,(439713/500000)⟩, ⟨areaIndex (0,3,4),false,(79969604569/125000000000)⟩,
   ⟨areaIndex (0,2,4),false,(217146496373/250000000000)⟩, ⟨areaIndex (0,2,3),false,(876797727279/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(88475092443/250000000000)⟩,
   ⟨areaIndex (0,1,4),false,(670270654553/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(380143416243/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(18728620419/200000000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,6),true,(347/500)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(123409/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(173079513799/500000000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(279/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(31875574799/62500000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(24528244791/250000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,6,9) true false
      [((1),[6, 13]), ((-1),[5, 6]), ((-1),[7, 12]), ((1),[5, 12])] (1395674509/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (4139123607/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (63859189547/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (11358480013/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (941399587/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (31366611/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (236680999/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (16949612911/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (3960661/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (82394424811/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (23918249029/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (771233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (771233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (219856376591/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,6) false false
      [((-1),[4, 7]), ((1),[0, 4]), ((1),[6]), ((-1),[0, 6])] (666281903257/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (31457/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,6) false false
      [((-1),[7]), ((1),[0]), ((1),[3, 6]), ((-1),[0, 6])] (88426971627/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (439713/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (79969604569/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (217146496373/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (876797727279/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (88475092443/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (670270654553/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (380143416243/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (18728620419/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (123409/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (173079513799/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (31875574799/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (24528244791/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,2,3) 6

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,2,5) 6

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (1,3,4) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (4,5,9) 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,4,5,6,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,5,6,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,3,6,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨6,1,2,3,5⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 3 1 2 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 2 4 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 6 0 2 4 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 8 0 2 4 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 4 0 1 3 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 4 0 3 6 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 4 1 3 7 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 7 0 1 4 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 4 7 1 2 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,1,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,3,6)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,2,4,6)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,2,5,6)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (1,5,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,5,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (4,5,7,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((-1),[(4,8,9),(2,4,9)]), ((-105741/100000),[(4,8,9)]), ((105741/100000),[(2,4,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 4 8 1 2 9 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[(1,2,7),(1,2,9)]), ((-1023/1000),[(1,2,7)]), ((-1023/1000),[(1,7,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-1),[(4,8,9),(2,4,9)]), ((-20164/15625),[(4,8,9)]), ((20164/15625),[(2,4,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 8)
        (c := 1) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 8) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation45 : Relation := .fan (0,1,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,3,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,2,7) 6

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,2,8) 6

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,3,8) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (1,4,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,3,4) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,4,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (2,5,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (3,5,9) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (3,6,8) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 8 1 3 5 6

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 1 3 2 5 8 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 1 6 2 4 5 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 2 6 1 4 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 7 8 2 3 4 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,3,4,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (4,7,8,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 1 7 2 3 5 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,4,7,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,4,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,4,7,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def terms67 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation68 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,3,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 5 9 1 2 4 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (2,3,8) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   clause67_holds S hs,
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[82, 75, 59],⟨areaIndex (0,1,3),true,(17757/62500)⟩⟩, .regular ⟨.polynomial 1,[23, 76, 54],⟨areaIndex (0,2,7),false,(345399/500000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 74, 33],⟨areaIndex (0,8,9),false,(253713/500000)⟩⟩, .regular ⟨.polynomial 3,[17, 68, 63],⟨areaIndex (2,3,6),false,(127/250)⟩⟩,
   .regular ⟨.polynomial 4,[16, 69, 52],⟨areaIndex (1,5,6),false,(585233/1000000)⟩⟩, .regular ⟨.polynomial 5,[15, 64, 48],⟨areaIndex (1,4,7),false,(118289/250000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 38, 34],⟨areaIndex (4,5,9),true,(279643/1000000)⟩⟩, .regular ⟨.polynomial 7,[93, 78, 92, 86, 28],⟨areaIndex (0,1,9),true,(104179/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 53, 57, 56, 11],⟨areaIndex (2,4,6),true,(19769/200000)⟩⟩, .regular ⟨.polynomial 9,[86, 48, 84, 51, 27],⟨areaIndex (3,5,7),true,(63957/500000)⟩⟩,
   .regular ⟨.polynomial 10,[78, 0, 69, 64, 19],⟨areaIndex (2,3,7),true,(4049/40000)⟩⟩, .regular ⟨.polynomial 11,[79, 51, 72, 63, 16],⟨areaIndex (1,3,9),true,(7497/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(7497/50000)⟩, ⟨areaIndex (2,3,7),true,(4049/40000)⟩, ⟨areaIndex (3,5,7),true,(63957/500000)⟩,
   ⟨areaIndex (2,4,6),true,(19769/200000)⟩, ⟨areaIndex (0,1,9),true,(104179/1000000)⟩, ⟨areaIndex (4,5,9),true,(279643/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(118289/250000)⟩, ⟨areaIndex (1,5,6),false,(585233/1000000)⟩, ⟨areaIndex (2,3,6),false,(127/250)⟩,
   ⟨areaIndex (0,8,9),false,(253713/500000)⟩, ⟨areaIndex (0,2,7),false,(345399/500000)⟩, ⟨areaIndex (0,1,3),true,(17757/62500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[79, 43, 68, 61, 20],⟨areaIndex (2,4,8),true,(61233/500000)⟩⟩, .regular ⟨.polynomial 13,[64, 45, 63, 6, 17],⟨areaIndex (4,5,7),true,(74601/500000)⟩⟩,
   .regular ⟨.polynomial 14,[80, 55, 75, 61, 19],⟨areaIndex (1,5,8),true,(23823/250000)⟩⟩, .regular ⟨.polynomial 15,[57, 42, 55, 45, 15],⟨areaIndex (3,5,8),true,(126631/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[81, 58, 76, 64, 12],⟨areaIndex (1,5,6),true,(36019/250000)⟩⟩, .regular ⟨.polynomial 16,[82, 59, 77, 65, 12],⟨areaIndex (2,3,6),true,(125063/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[92, 49, 90, 53, 15],⟨areaIndex (3,4,8),true,(102269/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 68, 90, 81, 27],⟨areaIndex (0,2,9),true,(55227/500000)⟩⟩,
   .regular ⟨.polynomial 19,[87, 95, 70, 19, 84, 98, 42],⟨areaIndex (1,4,7),true,(74253/500000)⟩⟩, .regular ⟨.polynomial 20,[71, 9, 53, 89, 70, 80, 31],⟨areaIndex (2,7,9),true,(99883/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[102, 77, 72, 105, 95, 87, 20],⟨areaIndex (1,4,6),true,(59371/500000)⟩⟩, .regular ⟨.polynomial 22,[72, 104, 94, 86, 3, 79, 44],⟨areaIndex (1,8,9),true,(264619/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(264619/1000000)⟩, ⟨areaIndex (1,4,6),true,(59371/500000)⟩, ⟨areaIndex (2,7,9),true,(99883/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(74253/500000)⟩, ⟨areaIndex (0,2,9),true,(55227/500000)⟩, ⟨areaIndex (3,4,8),true,(102269/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(125063/1000000)⟩, ⟨areaIndex (1,5,6),true,(36019/250000)⟩, ⟨areaIndex (3,5,8),true,(126631/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(23823/250000)⟩, ⟨areaIndex (4,5,7),true,(74601/500000)⟩, ⟨areaIndex (2,4,8),true,(61233/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[23, 74, 83, 104, 99, 91, 30],⟨areaIndex (0,1,7),true,(99429/500000)⟩⟩, .regular ⟨.polynomial 24,[101, 75, 64, 105, 100, 16, 31],⟨areaIndex (0,6,7),true,(82263/500000)⟩⟩,
   .regular ⟨.polynomial 25,[85, 13, 63, 93, 84, 76, 32],⟨areaIndex (1,7,8),true,(7881/62500)⟩⟩, .regular ⟨.polynomial 26,[112, 5, 98, 91, 19, 77, 35],⟨areaIndex (0,2,7),true,(272787/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[91, 60, 4, 78, 90, 61, 22],⟨areaIndex (2,8,9),true,(125129/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 104, 88],⟨areaIndex (0,1,3),true,(192429/500000)⟩⟩,
   .regular ⟨.polynomial 29,[104, 102, 11],⟨areaIndex (0,3,4),true,(288269/1000000)⟩⟩, .regular ⟨.polynomial 30,[105, 101, 15],⟨areaIndex (0,3,5),true,(312631/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[97, 92, 14],⟨areaIndex (1,2,3),true,(311063/1000000)⟩⟩, .regular ⟨.polynomial 32,[98, 10, 24],⟨areaIndex (1,2,4),true,(310587/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[99, 17, 82],⟨areaIndex (1,2,5),true,(82519/250000)⟩⟩, .regular ⟨.polynomial 34,[94, 8, 72],⟨areaIndex (1,3,8),true,(9753/31250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(9753/31250)⟩, ⟨areaIndex (1,2,5),true,(82519/250000)⟩, ⟨areaIndex (1,2,4),true,(310587/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(311063/1000000)⟩, ⟨areaIndex (0,3,5),true,(312631/1000000)⟩, ⟨areaIndex (0,3,4),true,(288269/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(192429/500000)⟩, ⟨areaIndex (2,8,9),true,(125129/1000000)⟩, ⟨areaIndex (0,2,7),true,(272787/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(7881/62500)⟩, ⟨areaIndex (0,6,7),true,(82263/500000)⟩, ⟨areaIndex (0,1,7),true,(99429/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[21, 9, 65],⟨areaIndex (1,5,7),true,(78597/250000)⟩⟩, .regular ⟨.polynomial 36,[26, 87, 80],⟨areaIndex (2,3,4),true,(11489/40000)⟩⟩,
   .regular ⟨.polynomial 37,[88, 16, 70],⟨areaIndex (2,4,9),true,(285883/1000000)⟩⟩, .regular ⟨.polynomial 38,[86, 10, 66],⟨areaIndex (2,5,9),true,(311129/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[26, 72, 68],⟨areaIndex (4,5,9),true,(167601/500000)⟩⟩, .support 40 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (105741/100000)⟩ [72, 45] ⟨areaIndex (2,4,8),true,(9489/62500)⟩,
   .support 41 ⟨areaIndex (1,2,7), areaIndex (1,2,9), areaIndex (1,7,9), (1023/1000)⟩ [106, 53] ⟨areaIndex (1,7,9),true,(174629/1000000)⟩, .regular ⟨.polynomial 42,[87],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 43,[6],⟨areaIndex (2,4,5),false,(28511/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[70, 104, 120, 20, 68, 64],⟨areaIndex (0,5,7),false,(70757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[71, 105, 121, 21, 130, 55],⟨areaIndex (1,5,7),false,(736551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[71, 103, 119, 128, 19, 111, 97],⟨areaIndex (2,7,8),true,(17969/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(17969/125000)⟩, ⟨areaIndex (1,5,7),false,(736551/1000000)⟩, ⟨areaIndex (0,5,7),false,(70757/100000)⟩,
   ⟨areaIndex (2,4,5),false,(28511/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,7,9),true,(174629/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(9489/62500)⟩, ⟨areaIndex (4,5,9),true,(167601/500000)⟩, ⟨areaIndex (2,5,9),true,(311129/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(285883/1000000)⟩, ⟨areaIndex (2,3,4),true,(11489/40000)⟩, ⟨areaIndex (1,5,7),true,(78597/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,6, false⟩,[68, 29, 120, 122, 66, 50],⟨areaIndex (3,6,8),false,(57601/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[69, 30, 121, 123, 66, 50],⟨areaIndex (3,8,9),false,(617953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[68, 89, 24, 125, 18, 92],⟨areaIndex (3,5,7),true,(8271/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[5, 80, 120, 121, 134, 34, 106],⟨areaIndex (1,6,8),true,(99713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[6, 81, 121, 122, 21, 96, 95],⟨areaIndex (3,4,8),true,(23733/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,3,5, true⟩,[67, 35, 113, 118, 62, 9],⟨areaIndex (3,5,6),false,(846333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[68, 36, 114, 119, 110, 12, 1],⟨areaIndex (4,6,8),true,(52161/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[67, 103, 38, 120, 34, 105, 41],⟨areaIndex (4,6,7),true,(10647/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[66, 99, 35, 115, 118, 108, 17],⟨areaIndex (2,7,9),true,(120213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[66, 6, 20, 116, 24, 111],⟨areaIndex (2,3,7),true,(26689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[67, 42, 43, 22, 120, 110, 18],⟨areaIndex (2,8,9),true,(161753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[65, 102, 109, 1, 122, 23, 115],⟨areaIndex (1,7,8),true,(168067/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(168067/1000000)⟩, ⟨areaIndex (2,8,9),true,(161753/1000000)⟩, ⟨areaIndex (2,3,7),true,(26689/250000)⟩,
   ⟨areaIndex (2,7,9),true,(120213/1000000)⟩, ⟨areaIndex (4,6,7),true,(10647/100000)⟩, ⟨areaIndex (4,6,8),true,(52161/500000)⟩,
   ⟨areaIndex (3,5,6),false,(846333/1000000)⟩, ⟨areaIndex (3,4,8),true,(23733/200000)⟩, ⟨areaIndex (1,6,8),true,(99713/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(8271/62500)⟩, ⟨areaIndex (3,8,9),false,(617953/1000000)⟩, ⟨areaIndex (3,6,8),false,(57601/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[66, 103, 110, 2, 106, 98, 5],⟨areaIndex (6,7,8),true,(1039/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,2, true⟩,[65, 93, 4, 111, 74, 72],⟨areaIndex (1,2,7),false,(273729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[66, 94, 5, 112, 68, 114],⟨areaIndex (2,3,7),false,(58051/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[67, 95, 6, 113, 18, 66],⟨areaIndex (2,5,7),false,(145787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[68, 96, 7, 114, 115, 23],⟨areaIndex (4,5,7),true,(79961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[1, 94, 17, 112, 77, 3],⟨areaIndex (1,2,8),false,(12251/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 95, 18, 113, 28, 110, 109],⟨areaIndex (3,4,8),true,(61987/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 96, 19, 114, 121, 16],⟨areaIndex (3,5,8),true,(131783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[71, 95, 9, 115, 24, 120],⟨areaIndex (2,3,8),false,(82879/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[71, 13, 108, 112, 121, 30, 114],⟨areaIndex (2,7,9),true,(8007/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[16, 100, 108, 2, 40, 154, 153],⟨areaIndex (0,1,8),true,(125071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[17, 101, 109, 3, 123, 31, 116],⟨areaIndex (2,8,9),true,(164907/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(164907/1000000)⟩, ⟨areaIndex (0,1,8),true,(125071/1000000)⟩, ⟨areaIndex (2,7,9),true,(8007/62500)⟩,
   ⟨areaIndex (2,3,8),false,(82879/125000)⟩, ⟨areaIndex (3,5,8),true,(131783/1000000)⟩, ⟨areaIndex (3,4,8),true,(61987/500000)⟩,
   ⟨areaIndex (1,2,8),false,(12251/20000)⟩, ⟨areaIndex (4,5,7),true,(79961/500000)⟩, ⟨areaIndex (2,5,7),false,(145787/250000)⟩,
   ⟨areaIndex (2,3,7),false,(58051/200000)⟩, ⟨areaIndex (1,2,7),false,(273729/500000)⟩, ⟨areaIndex (6,7,8),true,(1039/8000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[23, 11, 109, 111, 114, 4],⟨areaIndex (3,5,7),true,(133327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[23, 99, 109, 110, 55, 119, 118],⟨areaIndex (2,6,7),true,(3913/40000)⟩⟩,
   .support 44 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (20164/15625)⟩ [105, 78] ⟨areaIndex (2,4,8),true,(87397/500000)⟩, .regular ⟨.polynomial 45,[4, 147, 131],⟨areaIndex (0,1,4),true,(311071/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[150, 148, 9],⟨areaIndex (0,3,4),true,(154987/500000)⟩⟩, .regular ⟨.polynomial 47,[142, 132, 3],⟨areaIndex (1,2,7),true,(11353/40000)⟩⟩,
   .regular ⟨.polynomial 48,[143, 26, 124],⟨areaIndex (1,2,8),true,(285713/1000000)⟩⟩, .regular ⟨.polynomial 49,[138, 19, 116],⟨areaIndex (1,3,8),true,(354067/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[59, 37, 112],⟨areaIndex (1,4,9),true,(83227/200000)⟩⟩, .regular ⟨.polynomial 51,[23, 131, 124],⟨areaIndex (2,3,4),true,(73189/250000)⟩⟩,
   .regular ⟨.polynomial 52,[132, 12, 114],⟨areaIndex (2,4,9),true,(4908/15625)⟩⟩, .regular ⟨.polynomial 53,[130, 11, 110],⟨areaIndex (2,5,9),true,(350907/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(350907/1000000)⟩, ⟨areaIndex (2,4,9),true,(4908/15625)⟩, ⟨areaIndex (2,3,4),true,(73189/250000)⟩,
   ⟨areaIndex (1,4,9),true,(83227/200000)⟩, ⟨areaIndex (1,3,8),true,(354067/1000000)⟩, ⟨areaIndex (1,2,8),true,(285713/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(11353/40000)⟩, ⟨areaIndex (0,3,4),true,(154987/500000)⟩, ⟨areaIndex (0,1,4),true,(311071/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(87397/500000)⟩, ⟨areaIndex (2,6,7),true,(3913/40000)⟩, ⟨areaIndex (3,5,7),true,(133327/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[11, 120, 112],⟨areaIndex (3,5,9),true,(319327/1000000)⟩⟩, .regular ⟨.polynomial 55,[124, 122, 24],⟨areaIndex (3,6,8),true,(2527/8000)⟩⟩,
   .regular ⟨.polynomial 6,[21, 118, 114],⟨areaIndex (4,5,9),true,(172961/500000)⟩⟩, .regular ⟨.polynomial 7,[173, 158, 11, 67, 108],⟨areaIndex (0,1,9),true,(14233/125000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 15, 147, 142, 97],⟨areaIndex (2,3,7),true,(26767/250000)⟩⟩, .regular ⟨.polynomial 11,[56, 4, 150, 141, 45],⟨areaIndex (1,3,9),true,(7227/40000)⟩⟩,
   .regular ⟨.polynomial 13,[141, 122, 140, 3, 94],⟨areaIndex (4,5,7),true,(16199/100000)⟩⟩, .regular ⟨.polynomial 14,[56, 23, 152, 138, 47],⟨areaIndex (1,5,8),true,(59559/500000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 9, 163, 154, 100],⟨areaIndex (0,2,9),true,(2959/25000)⟩⟩, .regular ⟨.polynomial 19,[59, 168, 143, 63, 15, 16, 115],⟨areaIndex (1,4,7),true,(21763/125000)⟩⟩,
   .regular ⟨.polynomial 56,[136, 23, 77, 168, 154, 164, 103],⟨areaIndex (0,6,8),true,(13741/125000)⟩⟩, .regular ⟨.polynomial 57,[142, 5, 122, 62, 11, 15, 104],⟨areaIndex (2,8,9),true,(10729/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(10729/62500)⟩, ⟨areaIndex (0,6,8),true,(13741/125000)⟩, ⟨areaIndex (1,4,7),true,(21763/125000)⟩,
   ⟨areaIndex (0,2,9),true,(2959/25000)⟩, ⟨areaIndex (1,5,8),true,(59559/500000)⟩, ⟨areaIndex (4,5,7),true,(16199/100000)⟩,
   ⟨areaIndex (1,3,9),true,(7227/40000)⟩, ⟨areaIndex (2,3,7),true,(26767/250000)⟩, ⟨areaIndex (0,1,9),true,(14233/125000)⟩,
   ⟨areaIndex (4,5,9),true,(172961/500000)⟩, ⟨areaIndex (3,6,8),true,(2527/8000)⟩, ⟨areaIndex (3,5,9),true,(319327/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[147, 151, 5, 161, 146, 79, 32],⟨areaIndex (1,4,6),true,(25507/200000)⟩⟩, .regular ⟨.polynomial 23,[67, 147, 156, 177, 172, 63, 103],⟨areaIndex (0,1,7),true,(11169/50000)⟩⟩,
   .regular ⟨.polynomial 59,[155, 143, 11, 163, 17, 146, 105],⟨areaIndex (2,4,6),true,(108863/1000000)⟩⟩, .regular ⟨.polynomial 26,[23, 29, 170, 21, 11, 149, 107],⟨areaIndex (0,2,7),true,(145971/500000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 129, 144, 52, 151, 137, 56],⟨areaIndex (4,7,8),true,(95373/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 176, 160],⟨areaIndex (0,1,3),true,(20469/50000)⟩⟩,
   .regular ⟨.polynomial 32,[167, 5, 3],⟨areaIndex (1,2,4),true,(164699/500000)⟩⟩, .regular ⟨.polynomial 61,[162, 9, 146],⟨areaIndex (1,3,4),true,(45013/125000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 154, 147],⟨areaIndex (2,3,4),true,(73267/250000)⟩⟩, .regular ⟨.polynomial 38,[152, 9, 132],⟨areaIndex (2,5,9),true,(11177/31250)⟩⟩,
   .regular ⟨.polynomial 39,[15, 138, 134],⟨areaIndex (4,5,9),true,(34799/100000)⟩⟩, .regular ⟨.polynomial 62,[6, 139, 133],⟨areaIndex (4,8,9),true,(281373/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(281373/1000000)⟩, ⟨areaIndex (4,5,9),true,(34799/100000)⟩, ⟨areaIndex (2,5,9),true,(11177/31250)⟩,
   ⟨areaIndex (2,3,4),true,(73267/250000)⟩, ⟨areaIndex (1,3,4),true,(45013/125000)⟩, ⟨areaIndex (1,2,4),true,(164699/500000)⟩,
   ⟨areaIndex (0,1,3),true,(20469/50000)⟩, ⟨areaIndex (4,7,8),true,(95373/1000000)⟩, ⟨areaIndex (0,2,7),true,(145971/500000)⟩,
   ⟨areaIndex (2,4,6),true,(108863/1000000)⟩, ⟨areaIndex (0,1,7),true,(11169/50000)⟩, ⟨areaIndex (1,4,6),true,(25507/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 41 ⟨areaIndex (1,2,7), areaIndex (1,2,9), areaIndex (1,7,9), (1023/1000)⟩ [30, 119] ⟨areaIndex (1,7,9),true,(177649/1000000)⟩, .regular ⟨.polynomial 43,[4],⟨areaIndex (2,4,5),false,(176733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[134, 166, 182, 39, 10, 32, 160],⟨areaIndex (2,7,8),true,(3677/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,4), 8,1,3, true⟩,[127, 56, 16, 183, 136, 121, 171],⟨areaIndex (1,3,8),false,(1249/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[126, 94, 172, 177, 168, 37, 45],⟨areaIndex (4,6,8),true,(108111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[126, 14, 16, 178, 122, 69, 157],⟨areaIndex (3,5,6),false,(422899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[126, 162, 97, 179, 20, 164, 23],⟨areaIndex (4,6,7),true,(111099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,7), 6,2,3, true⟩,[53, 41, 170, 180, 129, 52],⟨areaIndex (2,3,6),false,(1586/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[50, 162, 64, 181, 4, 47],⟨areaIndex (3,6,8),false,(278259/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[70, 146, 57, 25, 13, 161, 160],⟨areaIndex (3,4,8),true,(5069/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[124, 161, 168, 29, 83, 179, 175],⟨areaIndex (1,5,7),true,(80189/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[125, 162, 169, 30, 40, 39, 175],⟨areaIndex (1,7,8),true,(177089/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(177089/1000000)⟩, ⟨areaIndex (1,5,7),true,(80189/200000)⟩, ⟨areaIndex (3,4,8),true,(5069/40000)⟩,
   ⟨areaIndex (3,6,8),false,(278259/500000)⟩, ⟨areaIndex (2,3,6),false,(1586/3125)⟩, ⟨areaIndex (4,6,7),true,(111099/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(422899/500000)⟩, ⟨areaIndex (4,6,8),true,(108111/1000000)⟩, ⟨areaIndex (1,3,8),false,(1249/2000)⟩,
   ⟨areaIndex (2,7,8),true,(3677/25000)⟩, ⟨areaIndex (2,4,5),false,(176733/250000)⟩, ⟨areaIndex (1,7,9),true,(177649/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[126, 163, 170, 31, 166, 34, 7],⟨areaIndex (6,7,8),true,(34381/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[125, 153, 51, 171, 11, 124],⟨areaIndex (2,5,7),false,(581363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[126, 154, 52, 172, 173, 15],⟨areaIndex (4,5,7),true,(162389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[1, 152, 12, 170, 135, 61],⟨areaIndex (1,2,8),false,(612063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 153, 13, 171, 178, 51],⟨areaIndex (3,5,8),true,(66173/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[127, 10, 164, 168, 177, 42, 170],⟨areaIndex (2,7,9),true,(133251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[12, 156, 40, 1, 24, 210, 209],⟨areaIndex (0,1,8),true,(127787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[13, 157, 41, 2, 179, 21, 172],⟨areaIndex (2,8,9),true,(95921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[11, 7, 165, 167, 170, 3],⟨areaIndex (3,5,7),true,(138091/1000000)⟩⟩, .support 44 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (20164/15625)⟩ [21, 133] ⟨areaIndex (2,4,8),true,(4407/25000)⟩,
   .regular ⟨.polynomial 45,[3, 202, 186],⟨areaIndex (0,1,4),true,(313787/1000000)⟩⟩, .regular ⟨.polynomial 46,[205, 203, 13],⟨areaIndex (0,3,4),true,(12509/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(12509/40000)⟩, ⟨areaIndex (0,1,4),true,(313787/1000000)⟩, ⟨areaIndex (2,4,8),true,(4407/25000)⟩,
   ⟨areaIndex (3,5,7),true,(138091/1000000)⟩, ⟨areaIndex (2,8,9),true,(95921/500000)⟩, ⟨areaIndex (0,1,8),true,(127787/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(133251/1000000)⟩, ⟨areaIndex (3,5,8),true,(66173/500000)⟩, ⟨areaIndex (1,2,8),false,(612063/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(162389/1000000)⟩, ⟨areaIndex (2,5,7),false,(581363/1000000)⟩, ⟨areaIndex (6,7,8),true,(34381/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[191, 12, 169],⟨areaIndex (1,3,8),true,(363089/1000000)⟩⟩, .regular ⟨.polynomial 50,[39, 24, 165],⟨areaIndex (1,4,9),true,(444753/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[184, 8, 166],⟨areaIndex (2,4,9),true,(319251/1000000)⟩⟩, .regular ⟨.polynomial 53,[182, 7, 162],⟨areaIndex (2,5,9),true,(188921/500000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 172, 164],⟨areaIndex (3,5,9),true,(324091/1000000)⟩⟩, .regular ⟨.polynomial 55,[176, 174, 16],⟨areaIndex (3,6,8),true,(80881/250000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 170, 166],⟨areaIndex (4,5,9),true,(348389/1000000)⟩⟩, .regular ⟨.polynomial 7,[225, 210, 8, 46, 160],⟨areaIndex (0,1,9),true,(23413/200000)⟩⟩,
   .regular ⟨.polynomial 10,[107, 11, 199, 194, 149],⟨areaIndex (2,3,7),true,(27141/250000)⟩⟩, .regular ⟨.polynomial 13,[192, 173, 191, 2, 145],⟨areaIndex (4,5,7),true,(81233/500000)⟩⟩,
   .regular ⟨.polynomial 14,[107, 17, 203, 189, 98],⟨areaIndex (1,5,8),true,(119323/1000000)⟩⟩, .regular ⟨.polynomial 16,[208, 185, 203, 191, 27],⟨areaIndex (1,5,6),true,(144213/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,6),true,(144213/1000000)⟩, ⟨areaIndex (1,5,8),true,(119323/1000000)⟩, ⟨areaIndex (4,5,7),true,(81233/500000)⟩,
   ⟨areaIndex (2,3,7),true,(27141/250000)⟩, ⟨areaIndex (0,1,9),true,(23413/200000)⟩, ⟨areaIndex (4,5,9),true,(348389/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(80881/250000)⟩, ⟨areaIndex (3,5,9),true,(324091/1000000)⟩, ⟨areaIndex (2,5,9),true,(188921/500000)⟩,
   ⟨areaIndex (2,4,9),true,(319251/1000000)⟩, ⟨areaIndex (1,4,9),true,(444753/1000000)⟩, ⟨areaIndex (1,3,8),true,(363089/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[4, 9, 215, 206, 152],⟨areaIndex (0,2,9),true,(1879/15625)⟩⟩, .regular ⟨.polynomial 19,[42, 220, 195, 43, 67, 13, 167],⟨areaIndex (1,4,7),true,(179591/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[188, 19, 2, 220, 206, 216, 155],⟨areaIndex (0,6,8),true,(27961/250000)⟩⟩, .regular ⟨.polynomial 58,[198, 202, 5, 212, 197, 3, 25],⟨areaIndex (1,4,6),true,(5121/40000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 70, 12, 207, 200, 29, 104],⟨areaIndex (1,7,9),true,(18127/100000)⟩⟩, .regular ⟨.polynomial 23,[47, 199, 208, 229, 224, 46, 155],⟨areaIndex (0,1,7),true,(23141/100000)⟩⟩,
   .regular ⟨.polynomial 59,[207, 195, 11, 215, 16, 198, 157],⟨areaIndex (2,4,6),true,(111917/1000000)⟩⟩, .regular ⟨.polynomial 26,[20, 25, 222, 73, 11, 201, 159],⟨areaIndex (0,2,7),true,(294607/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[47, 181, 196, 41, 203, 189, 108],⟨areaIndex (4,7,8),true,(47873/500000)⟩⟩, .regular ⟨.polynomial 28,[3, 228, 212],⟨areaIndex (0,1,3),true,(41741/100000)⟩⟩,
   .regular ⟨.polynomial 32,[219, 6, 3],⟨areaIndex (1,2,4),true,(166471/500000)⟩⟩, .regular ⟨.polynomial 33,[220, 11, 203],⟨areaIndex (1,2,5),true,(330213/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(330213/1000000)⟩, ⟨areaIndex (1,2,4),true,(166471/500000)⟩, ⟨areaIndex (0,1,3),true,(41741/100000)⟩,
   ⟨areaIndex (4,7,8),true,(47873/500000)⟩, ⟨areaIndex (0,2,7),true,(294607/1000000)⟩, ⟨areaIndex (2,4,6),true,(111917/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(23141/100000)⟩, ⟨areaIndex (1,7,9),true,(18127/100000)⟩, ⟨areaIndex (1,4,6),true,(5121/40000)⟩,
   ⟨areaIndex (0,6,8),true,(27961/250000)⟩, ⟨areaIndex (1,4,7),true,(179591/1000000)⟩, ⟨areaIndex (0,2,9),true,(1879/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 61,[215, 10, 199],⟨areaIndex (1,3,4),true,(365591/1000000)⟩⟩, .regular ⟨.polynomial 64,[11, 8, 189],⟨areaIndex (1,4,9),true,(453861/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 208, 201],⟨areaIndex (2,3,4),true,(73641/250000)⟩⟩, .regular ⟨.polynomial 39,[17, 191, 187],⟨areaIndex (4,5,9),true,(174233/500000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 192, 186],⟨areaIndex (4,8,9),true,(140873/500000)⟩⟩, .regular ⟨.polynomial 43,[2],⟨areaIndex (2,4,5),false,(176359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[186, 218, 234, 35, 10, 84, 212],⟨areaIndex (2,7,8),true,(147449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,4), 8,1,3, true⟩,[179, 50, 16, 235, 188, 173, 223],⟨areaIndex (1,3,8),false,(624209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[118, 193, 233, 234, 247, 20, 219],⟨areaIndex (1,6,8),true,(99731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[179, 147, 225, 230, 221, 35, 47],⟨areaIndex (4,6,8),true,(108679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[179, 15, 18, 231, 175, 122, 210],⟨areaIndex (3,5,6),false,(422873/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[179, 215, 23, 232, 21, 217, 25],⟨areaIndex (4,6,7),true,(55909/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(55909/500000)⟩, ⟨areaIndex (3,5,6),false,(422873/500000)⟩, ⟨areaIndex (4,6,8),true,(108679/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(99731/1000000)⟩, ⟨areaIndex (1,3,8),false,(624209/1000000)⟩, ⟨areaIndex (2,7,8),true,(147449/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(176359/250000)⟩, ⟨areaIndex (4,8,9),true,(140873/500000)⟩, ⟨areaIndex (4,5,9),true,(174233/500000)⟩,
   ⟨areaIndex (2,3,4),true,(73641/250000)⟩, ⟨areaIndex (1,4,9),true,(453861/1000000)⟩, ⟨areaIndex (1,3,4),true,(365591/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[44, 214, 3, 233, 4, 99],⟨areaIndex (3,6,8),false,(556389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[122, 198, 49, 26, 12, 213, 212],⟨areaIndex (3,4,8),true,(63709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[176, 213, 220, 29, 14, 231, 227],⟨areaIndex (1,5,7),true,(16043/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[177, 214, 221, 30, 92, 38, 227],⟨areaIndex (1,7,8),true,(178761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[178, 215, 222, 31, 218, 34, 6],⟨areaIndex (6,7,8),true,(139109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[177, 205, 47, 223, 11, 176],⟨areaIndex (2,5,7),false,(9074/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[178, 206, 48, 224, 225, 14],⟨areaIndex (4,5,7),true,(162481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[1, 204, 12, 222, 187, 113],⟨areaIndex (1,2,8),false,(611891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[2, 205, 13, 223, 132, 113],⟨areaIndex (2,3,8),false,(331493/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 206, 14, 224, 231, 48],⟨areaIndex (3,5,8),true,(33313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[180, 10, 217, 221, 230, 43, 223],⟨areaIndex (2,7,9),true,(67093/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[12, 209, 41, 1, 25, 263, 262],⟨areaIndex (0,1,8),true,(4021/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(4021/31250)⟩, ⟨areaIndex (2,7,9),true,(67093/500000)⟩, ⟨areaIndex (3,5,8),true,(33313/250000)⟩,
   ⟨areaIndex (2,3,8),false,(331493/500000)⟩, ⟨areaIndex (1,2,8),false,(611891/1000000)⟩, ⟨areaIndex (4,5,7),true,(162481/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(9074/15625)⟩, ⟨areaIndex (6,7,8),true,(139109/1000000)⟩, ⟨areaIndex (1,7,8),true,(178761/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(16043/40000)⟩, ⟨areaIndex (3,4,8),true,(63709/500000)⟩, ⟨areaIndex (3,6,8),false,(556389/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[13, 210, 42, 2, 232, 44, 225],⟨areaIndex (2,8,9),true,(5049/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[12, 8, 218, 220, 223, 3],⟨areaIndex (3,5,7),true,(69137/500000)⟩⟩,
   .support 44 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (20164/15625)⟩ [21, 186] ⟨areaIndex (2,4,8),true,(88257/500000)⟩, .regular ⟨.polynomial 45,[3, 255, 239],⟨areaIndex (0,1,4),true,(19667/62500)⟩⟩,
   .regular ⟨.polynomial 46,[258, 256, 14],⟨areaIndex (0,3,4),true,(156709/500000)⟩⟩, .regular ⟨.polynomial 48,[250, 20, 231],⟨areaIndex (1,2,8),true,(285731/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[245, 14, 223],⟨areaIndex (1,3,8),true,(364761/1000000)⟩⟩, .regular ⟨.polynomial 52,[237, 8, 219],⟨areaIndex (2,4,9),true,(160093/500000)⟩⟩,
   .regular ⟨.polynomial 53,[235, 7, 215],⟨areaIndex (2,5,9),true,(9699/25000)⟩⟩, .regular ⟨.polynomial 54,[7, 225, 217],⟨areaIndex (3,5,9),true,(162137/500000)⟩⟩,
   .regular ⟨.polynomial 55,[229, 227, 17],⟨areaIndex (3,6,8),true,(325109/1000000)⟩⟩, .regular ⟨.polynomial 6,[16, 223, 219],⟨areaIndex (4,5,9),true,(348481/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(348481/1000000)⟩, ⟨areaIndex (3,6,8),true,(325109/1000000)⟩, ⟨areaIndex (3,5,9),true,(162137/500000)⟩,
   ⟨areaIndex (2,5,9),true,(9699/25000)⟩, ⟨areaIndex (2,4,9),true,(160093/500000)⟩, ⟨areaIndex (1,3,8),true,(364761/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(285731/1000000)⟩, ⟨areaIndex (0,3,4),true,(156709/500000)⟩, ⟨areaIndex (0,1,4),true,(19667/62500)⟩,
   ⟨areaIndex (2,4,8),true,(88257/500000)⟩, ⟨areaIndex (3,5,7),true,(69137/500000)⟩, ⟨areaIndex (2,8,9),true,(5049/25000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 7,[278, 263, 8, 47, 213],⟨areaIndex (0,1,9),true,(117873/1000000)⟩⟩, .regular ⟨.polynomial 10,[160, 11, 252, 247, 202],⟨areaIndex (2,3,7),true,(54311/500000)⟩⟩,
   .regular ⟨.polynomial 13,[245, 226, 244, 2, 198],⟨areaIndex (4,5,7),true,(40621/250000)⟩⟩, .regular ⟨.polynomial 14,[39, 17, 256, 242, 151],⟨areaIndex (1,5,8),true,(119673/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[41, 271, 246, 42, 118, 11, 218],⟨areaIndex (1,4,7),true,(181043/1000000)⟩⟩, .regular ⟨.polynomial 56,[239, 17, 53, 271, 257, 267, 206],⟨areaIndex (0,6,8),true,(22493/200000)⟩⟩,
   .regular ⟨.polynomial 58,[249, 253, 3, 263, 248, 54, 24],⟨areaIndex (1,4,6),true,(64083/500000)⟩⟩, .regular ⟨.polynomial 63,[9, 121, 10, 258, 251, 28, 155],⟨areaIndex (1,7,9),true,(91189/500000)⟩⟩,
   .regular ⟨.polynomial 23,[46, 250, 259, 280, 275, 45, 206],⟨areaIndex (0,1,7),true,(46711/200000)⟩⟩, .regular ⟨.polynomial 59,[258, 246, 9, 266, 43, 249, 208],⟨areaIndex (2,4,6),true,(112821/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 23, 273, 124, 9, 252, 210],⟨areaIndex (0,2,7),true,(147591/500000)⟩⟩, .regular ⟨.polynomial 60,[44, 232, 247, 40, 254, 240, 159],⟨areaIndex (4,7,8),true,(95937/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(95937/1000000)⟩, ⟨areaIndex (0,2,7),true,(147591/500000)⟩, ⟨areaIndex (2,4,6),true,(112821/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(46711/200000)⟩, ⟨areaIndex (1,7,9),true,(91189/500000)⟩, ⟨areaIndex (1,4,6),true,(64083/500000)⟩,
   ⟨areaIndex (0,6,8),true,(22493/200000)⟩, ⟨areaIndex (1,4,7),true,(181043/1000000)⟩, ⟨areaIndex (1,5,8),true,(119673/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(40621/250000)⟩, ⟨areaIndex (2,3,7),true,(54311/500000)⟩, ⟨areaIndex (0,1,9),true,(117873/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 28,[3, 279, 263],⟨areaIndex (0,1,3),true,(83911/200000)⟩⟩, .regular ⟨.polynomial 65,[277, 274, 1],⟨areaIndex (0,4,7),true,(281937/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[0, 221, 238],⟨areaIndex (0,7,9),false,(504489/1000000)⟩⟩, .regular ⟨.polynomial 32,[272, 8, 5],⟨areaIndex (1,2,4),true,(333987/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[267, 11, 251],⟨areaIndex (1,3,4),true,(367043/1000000)⟩⟩, .regular ⟨.polynomial 64,[12, 9, 241],⟨areaIndex (1,4,9),true,(456421/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 260, 253],⟨areaIndex (2,3,4),true,(147311/500000)⟩⟩, .regular ⟨.polynomial 39,[16, 243, 239],⟨areaIndex (4,5,9),true,(87121/250000)⟩⟩,
   .regular ⟨.polynomial 62,[8, 244, 238],⟨areaIndex (4,8,9),true,(281937/1000000)⟩⟩, .support 67 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 6] ⟨areaIndex (0,1,9),true,(59189/500000)⟩,
   .regular ⟨.polynomial 43,[3],⟨areaIndex (2,4,5),false,(352689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[239, 271, 287, 35, 12, 137, 265],⟨areaIndex (2,7,8),true,(147529/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(147529/1000000)⟩, ⟨areaIndex (2,4,5),false,(352689/500000)⟩, ⟨areaIndex (0,1,9),true,(59189/500000)⟩,
   ⟨areaIndex (4,8,9),true,(281937/1000000)⟩, ⟨areaIndex (4,5,9),true,(87121/250000)⟩, ⟨areaIndex (2,3,4),true,(147311/500000)⟩,
   ⟨areaIndex (1,4,9),true,(456421/1000000)⟩, ⟨areaIndex (1,3,4),true,(367043/1000000)⟩, ⟨areaIndex (1,2,4),true,(333987/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(504489/1000000)⟩, ⟨areaIndex (0,4,7),true,(281937/1000000)⟩, ⟨areaIndex (0,1,3),true,(83911/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,6,4), 8,1,3, true⟩,[232, 50, 18, 288, 241, 226, 276],⟨areaIndex (1,3,8),false,(124823/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[231, 199, 277, 282, 273, 34, 47],⟨areaIndex (4,6,8),true,(108803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[231, 16, 19, 283, 227, 174, 262],⟨areaIndex (3,5,6),false,(84573/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[231, 267, 75, 284, 22, 269, 24],⟨areaIndex (4,6,7),true,(22399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[44, 266, 55, 285, 3, 43],⟨areaIndex (3,6,8),false,(556313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[174, 250, 49, 25, 12, 265, 264],⟨areaIndex (3,4,8),true,(127601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[228, 265, 272, 28, 66, 283, 279],⟨areaIndex (1,5,7),true,(401077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[229, 266, 273, 29, 37, 36, 279],⟨areaIndex (1,7,8),true,(89537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[230, 267, 274, 30, 270, 33, 6],⟨areaIndex (6,7,8),true,(17429/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[229, 257, 46, 275, 10, 228],⟨areaIndex (2,5,7),false,(290339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[0, 255, 10, 273, 238, 164],⟨areaIndex (1,2,8),false,(979/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[1, 256, 11, 274, 183, 164],⟨areaIndex (2,3,8),false,(662961/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(662961/1000000)⟩, ⟨areaIndex (1,2,8),false,(979/1600)⟩, ⟨areaIndex (2,5,7),false,(290339/500000)⟩,
   ⟨areaIndex (6,7,8),true,(17429/125000)⟩, ⟨areaIndex (1,7,8),true,(89537/500000)⟩, ⟨areaIndex (1,5,7),true,(401077/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(127601/1000000)⟩, ⟨areaIndex (3,6,8),false,(556313/1000000)⟩, ⟨areaIndex (4,6,7),true,(22399/200000)⟩,
   ⟨areaIndex (3,5,6),false,(84573/100000)⟩, ⟨areaIndex (4,6,8),true,(108803/1000000)⟩, ⟨areaIndex (1,3,8),false,(124823/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 257, 12, 275, 282, 46],⟨areaIndex (3,5,8),true,(26659/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[231, 9, 268, 272, 281, 41, 274],⟨areaIndex (2,7,9),true,(134357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[11, 260, 39, 1, 25, 314, 313],⟨areaIndex (0,1,8),true,(128909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[12, 261, 40, 2, 283, 42, 276],⟨areaIndex (2,8,9),true,(103193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[11, 7, 269, 271, 274, 3],⟨areaIndex (3,5,7),true,(1383/10000)⟩⟩, .support 44 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (20164/15625)⟩ [20, 237] ⟨areaIndex (2,4,8),true,(88317/500000)⟩,
   .regular ⟨.polynomial 45,[3, 306, 290],⟨areaIndex (0,1,4),true,(314909/1000000)⟩⟩, .regular ⟨.polynomial 46,[309, 307, 13],⟨areaIndex (0,3,4),true,(313601/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[295, 12, 273],⟨areaIndex (1,3,8),true,(182537/500000)⟩⟩, .regular ⟨.polynomial 52,[287, 7, 269],⟨areaIndex (2,4,9),true,(320357/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[285, 6, 265],⟨areaIndex (2,5,9),true,(196193/500000)⟩⟩, .regular ⟨.polynomial 54,[6, 275, 267],⟨areaIndex (3,5,9),true,(3243/10000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(3243/10000)⟩, ⟨areaIndex (2,5,9),true,(196193/500000)⟩, ⟨areaIndex (2,4,9),true,(320357/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(182537/500000)⟩, ⟨areaIndex (0,3,4),true,(313601/1000000)⟩, ⟨areaIndex (0,1,4),true,(314909/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(88317/500000)⟩, ⟨areaIndex (3,5,7),true,(1383/10000)⟩, ⟨areaIndex (2,8,9),true,(103193/500000)⟩,
   ⟨areaIndex (0,1,8),true,(128909/1000000)⟩, ⟨areaIndex (2,7,9),true,(134357/1000000)⟩, ⟨areaIndex (3,5,8),true,(26659/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 55,[279, 277, 15],⟨areaIndex (3,6,8),true,(40679/125000)⟩⟩, .regular ⟨.polynomial 10,[208, 8, 300, 295, 250],⟨areaIndex (2,3,7),true,(10863/100000)⟩⟩,
   .regular ⟨.polynomial 14,[86, 13, 303, 289, 198],⟨areaIndex (1,5,8),true,(14961/125000)⟩⟩, .regular ⟨.polynomial 68,[297, 272, 290, 10, 17],⟨areaIndex (3,5,8),true,(133299/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[36, 319, 294, 39, 166, 8, 266],⟨areaIndex (1,4,7),true,(181441/1000000)⟩⟩, .regular ⟨.polynomial 56,[287, 14, 101, 319, 305, 315, 254],⟨areaIndex (0,6,8),true,(112631/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[297, 301, 51, 311, 296, 102, 20],⟨areaIndex (1,4,6),true,(128179/1000000)⟩⟩, .regular ⟨.polynomial 63,[7, 169, 8, 306, 299, 24, 203],⟨areaIndex (1,7,9),true,(4571/25000)⟩⟩,
   .regular ⟨.polynomial 23,[43, 298, 307, 328, 323, 40, 254],⟨areaIndex (0,1,7),true,(117073/500000)⟩⟩, .regular ⟨.polynomial 59,[306, 294, 37, 314, 39, 297, 256],⟨areaIndex (2,4,6),true,(113073/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 20, 321, 172, 36, 300, 258],⟨areaIndex (0,2,7),true,(147669/500000)⟩⟩, .regular ⟨.polynomial 60,[40, 280, 295, 35, 302, 288, 207],⟨areaIndex (4,7,8),true,(95951/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(95951/1000000)⟩, ⟨areaIndex (0,2,7),true,(147669/500000)⟩, ⟨areaIndex (2,4,6),true,(113073/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(117073/500000)⟩, ⟨areaIndex (1,7,9),true,(4571/25000)⟩, ⟨areaIndex (1,4,6),true,(128179/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(112631/1000000)⟩, ⟨areaIndex (1,4,7),true,(181441/1000000)⟩, ⟨areaIndex (3,5,8),true,(133299/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(14961/125000)⟩, ⟨areaIndex (2,3,7),true,(10863/100000)⟩, ⟨areaIndex (3,6,8),true,(40679/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 28,[3, 327, 311],⟨areaIndex (0,1,3),true,(210073/500000)⟩⟩, .regular ⟨.polynomial 65,[325, 322, 1],⟨areaIndex (0,4,7),true,(281951/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[0, 269, 286],⟨areaIndex (0,7,9),false,(20179/40000)⟩⟩, .regular ⟨.polynomial 32,[320, 8, 5],⟨areaIndex (1,2,4),true,(83563/250000)⟩⟩,
   .regular ⟨.polynomial 61,[315, 11, 299],⟨areaIndex (1,3,4),true,(367441/1000000)⟩⟩, .regular ⟨.polynomial 64,[12, 9, 289],⟨areaIndex (1,4,9),true,(457281/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 308, 301],⟨areaIndex (2,3,4),true,(29463/100000)⟩⟩, .regular ⟨.polynomial 69,[17, 43, 296],⟨areaIndex (2,3,8),true,(349159/1000000)⟩⟩,
   .support 67 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [11, 5] ⟨areaIndex (0,1,9),true,(2967/25000)⟩, .regular ⟨.polynomial 43,[2],⟨areaIndex (2,4,5),false,(70537/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[286, 318, 334, 31, 11, 184, 312],⟨areaIndex (2,7,8),true,(147551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,4), 8,1,3, true⟩,[279, 45, 17, 335, 288, 273, 323],⟨areaIndex (1,3,8),false,(624089/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(624089/1000000)⟩, ⟨areaIndex (2,7,8),true,(147551/1000000)⟩, ⟨areaIndex (2,4,5),false,(70537/100000)⟩,
   ⟨areaIndex (0,1,9),true,(2967/25000)⟩, ⟨areaIndex (2,3,8),true,(349159/1000000)⟩, ⟨areaIndex (2,3,4),true,(29463/100000)⟩,
   ⟨areaIndex (1,4,9),true,(457281/1000000)⟩, ⟨areaIndex (1,3,4),true,(367441/1000000)⟩, ⟨areaIndex (1,2,4),true,(83563/250000)⟩,
   ⟨areaIndex (0,7,9),false,(20179/40000)⟩, ⟨areaIndex (0,4,7),true,(281951/1000000)⟩, ⟨areaIndex (0,1,3),true,(210073/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[278, 246, 324, 329, 320, 30, 42],⟨areaIndex (4,6,8),true,(27211/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,3,5, true⟩,[278, 15, 18, 330, 274, 221, 309],⟨areaIndex (3,5,6),false,(845729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[278, 314, 122, 331, 21, 316, 71],⟨areaIndex (4,6,7),true,(112043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[40, 313, 102, 332, 3, 39],⟨areaIndex (3,6,8),false,(556289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[221, 297, 44, 25, 11, 312, 311],⟨areaIndex (3,4,8),true,(31913/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[275, 312, 319, 27, 83, 32, 325],⟨areaIndex (1,7,8),true,(44783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[276, 313, 320, 28, 316, 29, 5],⟨areaIndex (6,7,8),true,(139501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[227, 27, 318, 11, 115, 332],⟨areaIndex (1,5,8),true,(11969/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[276, 304, 42, 322, 10, 275],⟨areaIndex (2,5,7),false,(145167/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 302, 10, 320, 327, 40],⟨areaIndex (3,5,8),true,(133301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[276, 7, 313, 317, 326, 36, 319],⟨areaIndex (2,7,9),true,(33597/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[9, 305, 34, 1, 22, 359, 358],⟨areaIndex (0,1,8),true,(64487/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(64487/500000)⟩, ⟨areaIndex (2,7,9),true,(33597/250000)⟩, ⟨areaIndex (3,5,8),true,(133301/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(145167/250000)⟩, ⟨areaIndex (1,5,8),true,(11969/100000)⟩, ⟨areaIndex (6,7,8),true,(139501/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(44783/250000)⟩, ⟨areaIndex (3,4,8),true,(31913/250000)⟩, ⟨areaIndex (3,6,8),false,(556289/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(112043/1000000)⟩, ⟨areaIndex (3,5,6),false,(845729/1000000)⟩, ⟨areaIndex (4,6,8),true,(27211/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[10, 306, 35, 2, 328, 37, 321],⟨areaIndex (2,8,9),true,(104101/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[9, 6, 314, 316, 319, 3],⟨areaIndex (3,5,7),true,(138307/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[2, 350, 334],⟨areaIndex (0,1,4),true,(157487/500000)⟩⟩, .regular ⟨.polynomial 46,[353, 351, 10],⟨areaIndex (0,3,4),true,(78413/250000)⟩⟩,
   .regular ⟨.polynomial 49,[339, 10, 317],⟨areaIndex (1,3,8),true,(91283/250000)⟩⟩, .regular ⟨.polynomial 52,[331, 6, 313],⟨areaIndex (2,4,9),true,(80097/250000)⟩⟩,
   .regular ⟨.polynomial 53,[329, 5, 309],⟨areaIndex (2,5,9),true,(197101/500000)⟩⟩, .regular ⟨.polynomial 54,[5, 319, 311],⟨areaIndex (3,5,9),true,(324307/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[323, 321, 13],⟨areaIndex (3,6,8),true,(325501/1000000)⟩⟩, .regular ⟨.polynomial 10,[252, 7, 344, 339, 294],⟨areaIndex (2,3,7),true,(13579/125000)⟩⟩,
   .regular ⟨.polynomial 68,[340, 315, 333, 8, 13],⟨areaIndex (3,5,8),true,(66651/500000)⟩⟩, .regular ⟨.polynomial 19,[31, 362, 337, 34, 209, 7, 309],⟨areaIndex (1,4,7),true,(45387/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(45387/250000)⟩, ⟨areaIndex (3,5,8),true,(66651/500000)⟩, ⟨areaIndex (2,3,7),true,(13579/125000)⟩,
   ⟨areaIndex (3,6,8),true,(325501/1000000)⟩, ⟨areaIndex (3,5,9),true,(324307/1000000)⟩, ⟨areaIndex (2,5,9),true,(197101/500000)⟩,
   ⟨areaIndex (2,4,9),true,(80097/250000)⟩, ⟨areaIndex (1,3,8),true,(91283/250000)⟩, ⟨areaIndex (0,3,4),true,(78413/250000)⟩,
   ⟨areaIndex (0,1,4),true,(157487/500000)⟩, ⟨areaIndex (3,5,7),true,(138307/1000000)⟩, ⟨areaIndex (2,8,9),true,(104101/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 58,[339, 343, 93, 353, 338, 144, 15],⟨areaIndex (1,4,6),true,(128181/1000000)⟩⟩, .regular ⟨.polynomial 63,[5, 211, 6, 348, 341, 66, 245],⟨areaIndex (1,7,9),true,(183029/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[37, 340, 349, 370, 365, 34, 296],⟨areaIndex (0,1,7),true,(46861/200000)⟩⟩, .regular ⟨.polynomial 59,[348, 336, 79, 356, 33, 339, 298],⟨areaIndex (2,4,6),true,(113157/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 17, 363, 214, 31, 342, 300],⟨areaIndex (0,2,7),true,(295393/1000000)⟩⟩, .regular ⟨.polynomial 70,[37, 320, 349, 10, 107, 81, 300],⟨areaIndex (2,4,8),true,(88367/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 369, 353],⟨areaIndex (0,1,3),true,(84061/200000)⟩⟩, .regular ⟨.polynomial 32,[360, 6, 3],⟨areaIndex (1,2,4),true,(167169/500000)⟩⟩,
   .regular ⟨.polynomial 61,[355, 8, 339],⟨areaIndex (1,3,4),true,(91887/250000)⟩⟩, .regular ⟨.polynomial 64,[9, 7, 329],⟨areaIndex (1,4,9),true,(457577/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 348, 341],⟨areaIndex (2,3,4),true,(36829/125000)⟩⟩, .regular ⟨.polynomial 69,[13, 36, 336],⟨areaIndex (2,3,8),true,(349183/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(349183/1000000)⟩, ⟨areaIndex (2,3,4),true,(36829/125000)⟩, ⟨areaIndex (1,4,9),true,(457577/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(91887/250000)⟩, ⟨areaIndex (1,2,4),true,(167169/500000)⟩, ⟨areaIndex (0,1,3),true,(84061/200000)⟩,
   ⟨areaIndex (2,4,8),true,(88367/500000)⟩, ⟨areaIndex (0,2,7),true,(295393/1000000)⟩, ⟨areaIndex (2,4,6),true,(113157/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(46861/200000)⟩, ⟨areaIndex (1,7,9),true,(183029/1000000)⟩, ⟨areaIndex (1,4,6),true,(128181/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[1],⟨areaIndex (2,4,5),false,(88171/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[325, 357, 373, 25, 8, 223, 351],⟨areaIndex (2,7,8),true,(73779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[316, 284, 362, 367, 358, 8, 33],⟨areaIndex (4,6,8),true,(1701/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[315, 351, 159, 368, 15, 353, 108],⟨areaIndex (4,6,7),true,(14007/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[257, 333, 34, 32, 7, 348, 347],⟨areaIndex (3,4,8),true,(25533/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[311, 348, 355, 19, 119, 24, 361],⟨areaIndex (1,7,8),true,(179143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[312, 349, 356, 20, 352, 21, 3],⟨areaIndex (6,7,8),true,(69759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[263, 20, 354, 7, 151, 368],⟨areaIndex (1,5,8),true,(119691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[312, 340, 33, 358, 7, 311],⟨areaIndex (2,5,7),false,(290333/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[0, 338, 7, 356, 321, 247],⟨areaIndex (1,2,8),false,(19121/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[1, 339, 8, 357, 266, 247],⟨areaIndex (2,3,8),false,(165739/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 340, 9, 358, 365, 33],⟨areaIndex (3,5,8),true,(133303/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(133303/1000000)⟩, ⟨areaIndex (2,3,8),false,(165739/250000)⟩, ⟨areaIndex (1,2,8),false,(19121/31250)⟩,
   ⟨areaIndex (2,5,7),false,(290333/500000)⟩, ⟨areaIndex (1,5,8),true,(119691/1000000)⟩, ⟨areaIndex (6,7,8),true,(69759/500000)⟩,
   ⟨areaIndex (1,7,8),true,(179143/1000000)⟩, ⟨areaIndex (3,4,8),true,(25533/200000)⟩, ⟨areaIndex (4,6,7),true,(14007/125000)⟩,
   ⟨areaIndex (4,6,8),true,(1701/15625)⟩, ⟨areaIndex (2,7,8),true,(73779/500000)⟩, ⟨areaIndex (2,4,5),false,(88171/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[314, 8, 351, 355, 364, 30, 357],⟨areaIndex (2,7,9),true,(134393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[47, 343, 28, 1, 18, 397, 396],⟨areaIndex (0,1,8),true,(128991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[48, 344, 29, 2, 366, 31, 359],⟨areaIndex (2,8,9),true,(8357/40000)⟩⟩, .regular ⟨.polynomial 46,[389, 387, 10],⟨areaIndex (0,3,4),true,(62733/200000)⟩⟩,
   .regular ⟨.polynomial 52,[366, 3, 348],⟨areaIndex (2,4,9),true,(320393/1000000)⟩⟩, .regular ⟨.polynomial 53,[364, 2, 344],⟨areaIndex (2,5,9),true,(15797/40000)⟩⟩,
   .regular ⟨.polynomial 55,[357, 355, 11],⟨areaIndex (3,6,8),true,(162759/500000)⟩⟩, .regular ⟨.polynomial 19,[23, 394, 369, 24, 241, 3, 341],⟨areaIndex (1,4,7),true,(90789/500000)⟩⟩,
   .regular ⟨.polynomial 56,[362, 6, 176, 394, 380, 390, 329],⟨areaIndex (0,6,8),true,(7043/62500)⟩⟩, .regular ⟨.polynomial 58,[372, 376, 126, 386, 371, 177, 12],⟨areaIndex (1,4,6),true,(64091/500000)⟩⟩,
   .regular ⟨.polynomial 23,[27, 372, 381, 402, 397, 26, 328],⟨areaIndex (0,1,7),true,(4687/20000)⟩⟩, .regular ⟨.polynomial 59,[380, 368, 111, 388, 25, 371, 330],⟨areaIndex (2,4,6),true,(56593/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(56593/500000)⟩, ⟨areaIndex (0,1,7),true,(4687/20000)⟩, ⟨areaIndex (1,4,6),true,(64091/500000)⟩,
   ⟨areaIndex (0,6,8),true,(7043/62500)⟩, ⟨areaIndex (1,4,7),true,(90789/500000)⟩, ⟨areaIndex (3,6,8),true,(162759/500000)⟩,
   ⟨areaIndex (2,5,9),true,(15797/40000)⟩, ⟨areaIndex (2,4,9),true,(320393/1000000)⟩, ⟨areaIndex (0,3,4),true,(62733/200000)⟩,
   ⟨areaIndex (2,8,9),true,(8357/40000)⟩, ⟨areaIndex (0,1,8),true,(128991/1000000)⟩, ⟨areaIndex (2,7,9),true,(134393/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 70,[28, 351, 380, 6, 138, 112, 331],⟨areaIndex (2,4,8),true,(88407/500000)⟩⟩, .regular ⟨.polynomial 60,[26, 354, 369, 23, 376, 362, 281],⟨areaIndex (4,7,8),true,(19191/200000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 401, 385],⟨areaIndex (0,1,3),true,(8407/20000)⟩⟩, .regular ⟨.polynomial 65,[399, 396, 1],⟨areaIndex (0,4,7),true,(56391/200000)⟩⟩,
   .regular ⟨.polynomial 66,[0, 343, 360],⟨areaIndex (0,7,9),false,(504471/1000000)⟩⟩, .regular ⟨.polynomial 32,[394, 7, 5],⟨areaIndex (1,2,4),true,(10449/31250)⟩⟩,
   .regular ⟨.polynomial 61,[389, 10, 373],⟨areaIndex (1,3,4),true,(183789/500000)⟩⟩, .support 67 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [8, 2] ⟨areaIndex (0,1,9),true,(23757/200000)⟩,
   .regular ⟨.barycentric ⟨(0,6,4), 8,1,3, true⟩,[348, 29, 11, 404, 357, 342, 392],⟨areaIndex (1,3,8),false,(624081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[347, 315, 393, 398, 389, 8, 28],⟨areaIndex (4,6,8),true,(27219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[346, 382, 190, 399, 14, 384, 139],⟨areaIndex (4,6,7),true,(5603/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[25, 381, 170, 400, 2, 24],⟨areaIndex (3,6,8),false,(556283/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,6,8),false,(556283/1000000)⟩, ⟨areaIndex (4,6,7),true,(5603/50000)⟩, ⟨areaIndex (4,6,8),true,(27219/250000)⟩,
   ⟨areaIndex (1,3,8),false,(624081/1000000)⟩, ⟨areaIndex (0,1,9),true,(23757/200000)⟩, ⟨areaIndex (1,3,4),true,(183789/500000)⟩,
   ⟨areaIndex (1,2,4),true,(10449/31250)⟩, ⟨areaIndex (0,7,9),false,(504471/1000000)⟩, ⟨areaIndex (0,4,7),true,(56391/200000)⟩,
   ⟨areaIndex (0,1,3),true,(8407/20000)⟩, ⟨areaIndex (4,7,8),true,(19191/200000)⟩, ⟨areaIndex (2,4,8),true,(88407/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[289, 365, 30, 28, 5, 380, 379],⟨areaIndex (3,4,8),true,(127669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[343, 380, 387, 51, 383, 18, 3],⟨areaIndex (6,7,8),true,(34881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[340, 3, 377, 381, 390, 21, 383],⟨areaIndex (2,7,9),true,(67197/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[73, 369, 20, 27, 12, 423, 422],⟨areaIndex (0,1,8),true,(32249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[4, 2, 377, 379, 382, 28],⟨areaIndex (3,5,7),true,(138309/1000000)⟩⟩, .regular ⟨.polynomial 45,[1, 413, 397],⟨areaIndex (0,1,4),true,(78749/250000)⟩⟩,
   .regular ⟨.polynomial 46,[416, 414, 5],⟨areaIndex (0,3,4),true,(313669/1000000)⟩⟩, .regular ⟨.polynomial 52,[393, 4, 375],⟨areaIndex (2,4,9),true,(160197/500000)⟩⟩,
   .regular ⟨.polynomial 10,[311, 3, 403, 398, 353],⟨areaIndex (2,3,7),true,(108633/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 420, 395, 18, 267, 2, 367],⟨areaIndex (1,4,7),true,(181587/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 7, 417, 268, 14, 396, 354],⟨areaIndex (0,2,7),true,(295411/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 397, 390],⟨areaIndex (2,3,4),true,(294633/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(294633/1000000)⟩, ⟨areaIndex (0,2,7),true,(295411/1000000)⟩, ⟨areaIndex (1,4,7),true,(181587/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(108633/1000000)⟩, ⟨areaIndex (2,4,9),true,(160197/500000)⟩, ⟨areaIndex (0,3,4),true,(313669/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(78749/250000)⟩, ⟨areaIndex (3,5,7),true,(138309/1000000)⟩, ⟨areaIndex (0,1,8),true,(32249/250000)⟩,
   ⟨areaIndex (2,7,9),true,(67197/500000)⟩, ⟨areaIndex (6,7,8),true,(34881/250000)⟩, ⟨areaIndex (3,4,8),true,(127669/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 43,[0],⟨areaIndex (2,4,5),false,(705367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[373, 405, 421, 9, 2, 271, 399],⟨areaIndex (2,7,8),true,(147561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[362, 398, 206, 415, 4, 400, 155],⟨areaIndex (4,6,7),true,(112061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[353, 0, 390, 394, 403, 7, 396],⟨areaIndex (2,7,9),true,(26879/200000)⟩⟩,
   .regular ⟨.polynomial 71,[7, 2, 389],⟨areaIndex (2,3,8),true,(174597/500000)⟩⟩, .regular ⟨.polynomial 52,[403, 1, 385],⟨areaIndex (2,4,9),true,(64079/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(64079/200000)⟩, ⟨areaIndex (2,3,8),true,(174597/500000)⟩, ⟨areaIndex (2,7,9),true,(26879/200000)⟩,
   ⟨areaIndex (4,6,7),true,(112061/1000000)⟩, ⟨areaIndex (2,7,8),true,(147561/1000000)⟩, ⟨areaIndex (2,4,5),false,(705367/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(11353/40000)⟩, ⟨areaIndex (1,2,8),true,(285731/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(174597/500000)⟩, ⟨areaIndex (2,4,5),false,(705367/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(64079/200000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,5,6),true,(347/500)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphmStage1
