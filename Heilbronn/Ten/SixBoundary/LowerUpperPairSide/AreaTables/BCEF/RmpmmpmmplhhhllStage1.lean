module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHHHLL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhllStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((128003/1000000),(953339/4000000)), ((3417/31250),(268273/1000000)), ((673943/1000000),(26121/31250)), ((142383/200000),(907/1000)), ((3417/31250),(268273/1000000)), ((52401/62500),(244631/250000)), ((25293/125000),(388949/1000000)), ((206219/500000),(315201/500000)), ((135457/250000),(167169/250000)), ((336069/1000000),(465179/1000000)), ((275291/500000),(69159/100000)), ((640659/1000000),(846147/1000000)), ((449419/500000),(1)), ((680741/2000000),(107091/200000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false,
   Bracket.fact (0,6,7) false, Bracket.fact (0,6,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,6) false, Bracket.fact (1,5,6) false, Bracket.fact (1,6,7) false,
   Bracket.fact (1,6,8) false, Bracket.fact (1,7,9) false, Bracket.fact (2,4,6) true,
   Bracket.fact (2,4,8) false, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (4,6,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (6,7,8) true, Bracket.fact (6,7,9) true, Bracket.fact (6,8,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,6,8) false, Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(71733126361/125000000000)⟩, ⟨areaIndex (3,5,6),false,(17237923367/31250000000)⟩, ⟨areaIndex (3,4,9),false,(2008125117/3906250000)⟩,
   ⟨areaIndex (3,4,6),false,(2010416487/3906250000)⟩, ⟨areaIndex (2,6,9),false,(458067027459/1000000000000)⟩, ⟨areaIndex (2,6,8),false,(4765504371/10000000000)⟩,
   ⟨areaIndex (2,5,8),false,(587522860649/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(125674871509/200000000000)⟩, ⟨areaIndex (2,4,8),false,(495380750053/1000000000000)⟩,
   ⟨areaIndex (2,3,8),false,(24852152801/62500000000)⟩, ⟨areaIndex (2,3,7),false,(2680053179/7812500000)⟩, ⟨areaIndex (2,3,6),false,(5297472777/7812500000)⟩,
   ⟨areaIndex (2,3,5),false,(232580225217/250000000000)⟩, ⟨areaIndex (2,3,4),false,(838148293/1000000000)⟩, ⟨areaIndex (1,6,9),false,(132454216803/250000000000)⟩,
   ⟨areaIndex (1,4,9),false,(27833/31250)⟩, ⟨areaIndex (1,4,8),false,(291123/500000)⟩, ⟨areaIndex (1,4,7),false,(139833/250000)⟩,
   ⟨areaIndex (1,3,9),false,(31541997747/62500000000)⟩, ⟨areaIndex (1,3,5),false,(7583619373/7812500000)⟩, ⟨areaIndex (1,3,4),false,(27833/31250)⟩,
   ⟨areaIndex (1,2,4),false,(11352/15625)⟩, ⟨areaIndex (1,2,3),false,(1287033/1953125)⟩, ⟨areaIndex (0,6,9),false,(22971385529/50000000000)⟩,
   ⟨areaIndex (0,5,9),false,(850521/1000000)⟩, ⟨areaIndex (0,5,8),false,(58821181839/100000000000)⟩, ⟨areaIndex (0,5,7),false,(142180745049/250000000000)⟩,
   ⟨areaIndex (0,4,9),false,(10609698601/12500000000)⟩, ⟨areaIndex (0,4,8),false,(273504273783/500000000000)⟩, ⟨areaIndex (0,4,7),false,(140083174317/250000000000)⟩,
   ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,5),false,(850521/1000000)⟩, ⟨areaIndex (0,3,4),false,(12627339473/15625000000)⟩,
   ⟨areaIndex (0,2,8),false,(344401028169/500000000000)⟩, ⟨areaIndex (0,2,5),false,(22216459041/31250000000)⟩, ⟨areaIndex (0,2,4),false,(763217625203/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(99656663731/125000000000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,6),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(279/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(21081117027/62500000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(30367332031/250000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(192885522563/1000000000000)⟩, ⟨areaIndex (2,3,7),true,(56663653119/500000000000)⟩, ⟨areaIndex (2,3,6),true,(84342450119/250000000000)⟩,
   ⟨areaIndex (2,3,5),true,(22896167379/31250000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,6,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(3417/31250)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(804479197227/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(731727/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(27615620147/200000000000)⟩, ⟨areaIndex (1,2,7),true,(13633311123/100000000000)⟩, ⟨areaIndex (1,2,4),true,(40567/100000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(2428456809/20000000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,7),true,(1407341486387/4000000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(516355101133/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(1609465741369/4000000000000)⟩, ⟨areaIndex (0,2,7),true,(780015018283/4000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(2157517753939/4000000000000)⟩, ⟨areaIndex (0,2,3),true,(65190800627/125000000000)⟩, ⟨areaIndex (0,1,9),true,(69137536217/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(3417/31250)⟩, ⟨areaIndex (0,1,3),true,(2997660527/15625000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (71733126361/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,6) true false
      [((-1),[7]), ((-1),[5, 6]), ((1),[5]), ((1),[3, 6])] (17237923367/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (2008125117/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true false
      [((1),[4, 7]), ((-1),[3, 4]), ((-1),[7]), ((-1),[6]), ((1),[]), ((1),[3, 6])] (2010416487/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,9) false false
      [((-1),[6, 13]), ((1),[2, 13]), ((1),[7, 12]), ((-1),[2, 7])] (458067027459/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,6,8) false false
      [((-1),[6, 11]), ((1),[2, 11]), ((1),[7, 10]), ((-1),[2, 7])] (4765504371/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (587522860649/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (125674871509/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (495380750053/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (24852152801/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (2680053179/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,6) true false
      [((1),[7]), ((-1),[2, 7]), ((-1),[3, 6]), ((1),[2, 3])] (5297472777/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (232580225217/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (838148293/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,6,9) false false
      [((-1),[6, 13]), ((1),[1, 13]), ((1),[7, 12]), ((-1),[1, 7])] (132454216803/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (27833/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (291123/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (139833/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (31541997747/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (7583619373/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (27833/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (11352/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (1287033/1953125) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (22971385529/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (850521/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (58821181839/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (142180745049/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (10609698601/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false false
      [((-1),[4, 11]), ((1),[0, 4]), ((1),[10]), ((-1),[0, 10])] (273504273783/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (140083174317/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[0])] (850521/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (12627339473/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (344401028169/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (22216459041/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (763217625203/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (99656663731/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (21081117027/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (30367332031/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (192885522563/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true true
      [((-1),[9]), ((1),[2, 9]), ((1),[3, 8]), ((-1),[2, 3])] (56663653119/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,6) true true
      [((-1),[7]), ((1),[2, 7]), ((1),[3, 6]), ((-1),[2, 3])] (84342450119/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (22896167379/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (3417/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (804479197227/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (731727/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (27615620147/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (13633311123/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (40567/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,6) false true
      [((-1),[5, 6]), ((1),[0, 6])] (2428456809/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (1407341486387/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (516355101133/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (1609465741369/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (780015018283/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (2157517753939/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (65190800627/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (69137536217/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (3417/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (2997660527/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,6,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,2,4,6,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,6,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,6⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,6,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,5,6,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,3,6⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,2,3,5,6⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,2,6,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,0,4,6,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,2,3,4,6⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,0,2,6,7⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,0,4,5,6⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨9,0,4,6,7⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,0,5,6,7⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨9,2,3,4,6⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 3 2 4 5 6

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 3 2 4 5 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 4 2 5 6 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 9 1 2 3 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 9 1 2 4 6

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 9 1 3 4 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 9 1 4 5 6

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 0 9 2 4 5 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 1 3 0 2 7 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 3 0 5 7 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 3 2 4 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 1 3 2 5 7 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 3 4 5 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 4 0 3 6 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 4 0 5 6 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 4 2 5 6 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 4 0 6 7 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 4 1 6 7 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 4 3 6 7 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 7 0 3 4 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 7 0 3 4 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 7 3 5 6 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 3 4 0 6 7 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 3 9 2 4 7 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 4 6 0 1 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 9 0 1 3 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 6 7 0 3 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 6 7 0 3 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 6 7 0 4 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 6 8 0 1 3 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 6 8 0 3 4 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,3,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,6,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,5,6,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,5,6,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,6,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,2,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,2,4,6)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,5,6,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,3,6,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,4,7,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,4,7,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,5,7,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (2,5,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (2,6,7,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (2,6,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (3,4,6,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (3,5,6,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (3,5,8,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def terms71 : SignedPoly := [((1),[(2,4,8),(2,6,8)]), ((1023/1000),[(2,4,8)]), ((1023/1000),[(4,6,8)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 6) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms72 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms73 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(4,6,7)]), ((-1),[(6,7,9)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms74 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(5,6,7)]), ((-1),[(6,7,9)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 5 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms75 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(4,6,7)]), ((-1),[(6,7,9)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms76 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation77 : Relation := .fan (0,3,9) 7

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .fan (0,5,8) 6

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (0,8,9) 7

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .fan (1,2,4) 6

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (1,2,5) 6

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (1,3,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (1,6,9) 7

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .fan (2,3,5) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (2,4,8) 7

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (2,4,9) 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .fan (2,5,9) 7

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .fan (2,6,8) 7

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .fan (2,6,9) 7

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .fan (3,4,6) 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (3,4,9) 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (3,5,6) 8

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (3,5,9) 8

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨2,4,6,7,8⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨3,1,4,6,9⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨3,2,5,6,8⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨3,5,6,8,9⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨4,2,5,6,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨5,2,3,6,9⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨5,4,6,7,8⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨6,0,3,5,8⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨6,2,4,5,8⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨8,0,3,5,6⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 0 3 4 5 8 9

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 0 4 5 6 7 9

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 0 9 2 3 4 6

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .six 0 9 2 4 5 6

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .six 0 9 2 4 5 8

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .six 2 4 3 5 6 8

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .six 2 7 3 4 6 8

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .six 2 7 4 5 6 8

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .six 3 6 2 4 5 8

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .six 3 9 2 5 7 8

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .six 4 8 1 2 3 5

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .six 4 8 2 3 5 6

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .six 5 6 2 3 4 8

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .six 6 7 0 5 8 9

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .six 6 7 2 4 5 8

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .six 6 8 0 3 4 9

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .six 6 9 2 4 5 8

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .six 7 9 2 3 4 6

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .affine (0,4,6,8)

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .affine (0,4,6,9)

def clause125 : Clause := [(relation125.index facts true).getD []]

def relation126 : Relation := .affine (1,3,4,8)

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .affine (1,4,6,7)

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .affine (1,6,7,9)

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .affine (3,4,8,9)

def clause129 : Clause := [(relation129.index facts false).getD []]

def terms130 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause130 : Clause := [(terms130.index facts).getD []]

theorem clause130_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause130).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms130 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms130,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   clause71_holds S hs,
   clause72_holds S hs,
   clause73_holds S hs,
   clause74_holds S hs,
   clause75_holds S hs,
   clause76_holds S hs,
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   clause130_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[23, 78, 37],⟨areaIndex (0,6,7),false,(68357/250000)⟩⟩, .regular ⟨.polynomial 1,[77, 73, 65],⟨areaIndex (1,2,3),true,(17133/50000)⟩⟩,
   .regular ⟨.polynomial 2,[95, 81, 92, 87, 29],⟨areaIndex (0,2,6),true,(205587/1000000)⟩⟩, .regular ⟨.polynomial 3,[92, 83, 90, 88, 31],⟨areaIndex (0,3,6),true,(66901/500000)⟩⟩,
   .regular ⟨.polynomial 4,[71, 62, 69, 65, 16],⟨areaIndex (2,4,6),true,(4537/40000)⟩⟩, .regular ⟨.polynomial 5,[72, 58, 68, 65, 13],⟨areaIndex (2,3,7),true,(83249/500000)⟩⟩,
   .regular ⟨.polynomial 6,[106, 54, 2, 79, 37],⟨areaIndex (1,3,6),true,(47373/250000)⟩⟩, .regular ⟨.polynomial 7,[96, 53, 3, 57, 10],⟨areaIndex (0,3,8),true,(149583/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[82, 2, 80, 75, 30],⟨areaIndex (3,4,7),true,(70707/250000)⟩⟩, .regular ⟨.polynomial 9,[82, 55, 2, 56, 10],⟨areaIndex (1,3,8),true,(167579/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[109, 61, 99, 80, 30],⟨areaIndex (0,4,6),true,(106717/1000000)⟩⟩, .regular ⟨.polynomial 11,[97, 50, 94, 52, 39],⟨areaIndex (4,5,9),true,(66901/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(66901/500000)⟩, ⟨areaIndex (0,4,6),true,(106717/1000000)⟩, ⟨areaIndex (1,3,8),true,(167579/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(70707/250000)⟩, ⟨areaIndex (0,3,8),true,(149583/1000000)⟩, ⟨areaIndex (1,3,6),true,(47373/250000)⟩,
   ⟨areaIndex (2,3,7),true,(83249/500000)⟩, ⟨areaIndex (2,4,6),true,(4537/40000)⟩, ⟨areaIndex (0,3,6),true,(66901/500000)⟩,
   ⟨areaIndex (0,2,6),true,(205587/1000000)⟩, ⟨areaIndex (1,2,3),true,(17133/50000)⟩, ⟨areaIndex (0,6,7),false,(68357/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[79, 55, 7, 64, 15],⟨areaIndex (2,4,5),true,(145901/1000000)⟩⟩, .regular ⟨.polynomial 13,[95, 70, 94, 71, 47],⟨areaIndex (5,6,9),true,(74197/500000)⟩⟩,
   .regular ⟨.polynomial 14,[98, 51, 92, 54, 13],⟨areaIndex (4,7,9),true,(1513/10000)⟩⟩, .regular ⟨.polynomial 15,[74, 61, 70, 65, 24],⟨areaIndex (4,6,8),true,(65253/500000)⟩⟩,
   .regular ⟨.polynomial 16,[111, 1, 94, 85, 43],⟨areaIndex (1,7,9),true,(100689/1000000)⟩⟩, .regular ⟨.polynomial 17,[107, 54, 95, 71, 40],⟨areaIndex (2,7,9),true,(54369/500000)⟩⟩,
   .regular ⟨.polynomial 18,[101, 4, 97, 6, 42],⟨areaIndex (4,6,9),true,(10311/62500)⟩⟩, .regular ⟨.polynomial 19,[102, 56, 97, 0, 42],⟨areaIndex (4,7,9),true,(86939/500000)⟩⟩,
   .regular ⟨.polynomial 20,[101, 57, 98, 6, 43],⟨areaIndex (5,7,9),true,(85261/500000)⟩⟩, .regular ⟨.polynomial 21,[83, 2, 75, 70, 28],⟨areaIndex (3,6,9),true,(148293/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 18, 65, 116, 80, 111, 53],⟨areaIndex (2,4,6),true,(19483/125000)⟩⟩, .regular ⟨.polynomial 23,[10, 15, 64, 117, 82, 111, 55],⟨areaIndex (2,5,8),true,(326613/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(326613/1000000)⟩, ⟨areaIndex (2,4,6),true,(19483/125000)⟩, ⟨areaIndex (3,6,9),true,(148293/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(85261/500000)⟩, ⟨areaIndex (4,7,9),true,(86939/500000)⟩, ⟨areaIndex (4,6,9),true,(10311/62500)⟩,
   ⟨areaIndex (2,7,9),true,(54369/500000)⟩, ⟨areaIndex (1,7,9),true,(100689/1000000)⟩, ⟨areaIndex (4,6,8),true,(65253/500000)⟩,
   ⟨areaIndex (4,7,9),true,(1513/10000)⟩, ⟨areaIndex (5,6,9),true,(74197/500000)⟩, ⟨areaIndex (2,4,5),true,(145901/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[82, 107, 78, 110, 81, 13, 59],⟨areaIndex (5,6,9),true,(6629/40000)⟩⟩, .regular ⟨.polynomial 25,[23, 103, 19, 120, 97, 115, 55],⟨areaIndex (1,2,7),true,(27849/200000)⟩⟩,
   .regular ⟨.polynomial 26,[103, 105, 3, 121, 96, 116, 53],⟨areaIndex (1,2,6),true,(187027/1000000)⟩⟩, .regular ⟨.polynomial 27,[101, 105, 18, 122, 99, 110, 44],⟨areaIndex (0,3,9),true,(153487/500000)⟩⟩,
   .regular ⟨.polynomial 28,[99, 107, 71, 123, 98, 109, 55],⟨areaIndex (1,5,6),true,(63567/500000)⟩⟩, .regular ⟨.polynomial 29,[16, 107, 71, 119, 89, 110, 56],⟨areaIndex (2,5,7),true,(24063/200000)⟩⟩,
   .regular ⟨.polynomial 30,[122, 20, 83, 130, 121, 102, 52],⟨areaIndex (0,7,8),true,(133453/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 131, 109, 104, 112, 103, 57],⟨areaIndex (1,3,9),true,(1891/6250)⟩⟩,
   .regular ⟨.polynomial 32,[92, 22, 85, 106, 91, 104, 54],⟨areaIndex (4,7,8),true,(33259/200000)⟩⟩, .regular ⟨.polynomial 33,[3, 23, 86, 106, 9, 105, 55],⟨areaIndex (5,7,8),true,(190229/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[75, 2, 73, 107, 22, 24, 54],⟨areaIndex (5,8,9),true,(140769/1000000)⟩⟩, .regular ⟨.polynomial 35,[81, 134, 115, 109, 27, 105, 51],⟨areaIndex (0,3,6),true,(158233/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(158233/1000000)⟩, ⟨areaIndex (5,8,9),true,(140769/1000000)⟩, ⟨areaIndex (5,7,8),true,(190229/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(33259/200000)⟩, ⟨areaIndex (1,3,9),true,(1891/6250)⟩, ⟨areaIndex (0,7,8),true,(133453/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(24063/200000)⟩, ⟨areaIndex (1,5,6),true,(63567/500000)⟩, ⟨areaIndex (0,3,9),true,(153487/500000)⟩,
   ⟨areaIndex (1,2,6),true,(187027/1000000)⟩, ⟨areaIndex (1,2,7),true,(27849/200000)⟩, ⟨areaIndex (5,6,9),true,(6629/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[11, 135, 115, 107, 117, 106, 51],⟨areaIndex (0,5,6),true,(127063/1000000)⟩⟩, .regular ⟨.polynomial 37,[95, 106, 91, 108, 94, 107, 58],⟨areaIndex (5,6,9),true,(87001/500000)⟩⟩,
   .regular ⟨.polynomial 38,[75, 131, 116, 15, 117, 98, 45],⟨areaIndex (0,6,7),true,(36047/250000)⟩⟩, .regular ⟨.polynomial 39,[76, 116, 22, 16, 107, 99, 46],⟨areaIndex (1,6,7),true,(126307/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[77, 107, 85, 17, 18, 100, 47],⟨areaIndex (3,6,7),true,(9233/62500)⟩⟩, .regular ⟨.polynomial 41,[93, 133, 127, 35, 129, 101, 73],⟨areaIndex (2,5,7),true,(15183/125000)⟩⟩,
   .regular ⟨.polynomial 42,[131, 95, 92, 134, 34, 102, 70],⟨areaIndex (2,3,7),true,(7063/40000)⟩⟩, .regular ⟨.polynomial 43,[91, 96, 89, 1, 90, 99, 53],⟨areaIndex (5,6,8),true,(66889/500000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 93, 81, 133, 122, 95, 67],⟨areaIndex (3,4,7),true,(142261/500000)⟩⟩, .regular ⟨.polynomial 45,[105, 89, 12, 107, 98, 94, 53],⟨areaIndex (3,7,9),true,(1579/15625)⟩⟩,
   .regular ⟨.polynomial 46,[146, 89, 134, 116, 144, 97, 65],⟨areaIndex (0,4,6),true,(279/2500)⟩⟩, .regular ⟨.polynomial 47,[147, 27, 119, 130, 143, 96, 62],⟨areaIndex (0,3,7),true,(34763/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(34763/250000)⟩, ⟨areaIndex (0,4,6),true,(279/2500)⟩, ⟨areaIndex (3,7,9),true,(1579/15625)⟩,
   ⟨areaIndex (3,4,7),true,(142261/500000)⟩, ⟨areaIndex (5,6,8),true,(66889/500000)⟩, ⟨areaIndex (2,3,7),true,(7063/40000)⟩,
   ⟨areaIndex (2,5,7),true,(15183/125000)⟩, ⟨areaIndex (3,6,7),true,(9233/62500)⟩, ⟨areaIndex (1,6,7),true,(126307/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(36047/250000)⟩, ⟨areaIndex (5,6,9),true,(87001/500000)⟩, ⟨areaIndex (0,5,6),true,(127063/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[137, 86, 100, 9, 134, 7, 79],⟨areaIndex (4,6,7),true,(26951/250000)⟩⟩, .regular ⟨.polynomial 49,[138, 86, 98, 10, 21, 0, 76],⟨areaIndex (3,6,7),true,(81213/500000)⟩⟩,
   .regular ⟨.polynomial 50,[136, 87, 38, 11, 133, 88, 74],⟨areaIndex (4,6,7),true,(108737/1000000)⟩⟩, .regular ⟨.polynomial 51,[151, 7, 124, 131, 149, 97, 82],⟨areaIndex (1,6,8),true,(12831/100000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 132, 136, 98, 4, 36, 84],⟨areaIndex (6,7,8),true,(19137/200000)⟩⟩, .regular ⟨.polynomial 53,[5, 131, 7],⟨areaIndex (0,3,9),true,(83277/250000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 15, 3],⟨areaIndex (0,4,7),true,(14581/40000)⟩⟩, .regular ⟨.polynomial 55,[18, 16, 93],⟨areaIndex (0,5,7),true,(364251/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 136, 12],⟨areaIndex (0,5,8),true,(353841/1000000)⟩⟩, .regular ⟨.polynomial 57,[18, 135, 94],⟨areaIndex (0,6,9),true,(82547/250000)⟩⟩,
   .regular ⟨.polynomial 58,[32, 130, 15],⟨areaIndex (1,2,3),true,(20441/50000)⟩⟩, .regular ⟨.polynomial 59,[32, 129, 36],⟨areaIndex (1,2,4),true,(435891/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(435891/1000000)⟩, ⟨areaIndex (1,2,3),true,(20441/50000)⟩, ⟨areaIndex (0,6,9),true,(82547/250000)⟩,
   ⟨areaIndex (0,5,8),true,(353841/1000000)⟩, ⟨areaIndex (0,5,7),true,(364251/1000000)⟩, ⟨areaIndex (0,4,7),true,(14581/40000)⟩,
   ⟨areaIndex (0,3,9),true,(83277/250000)⟩, ⟨areaIndex (6,7,8),true,(19137/200000)⟩, ⟨areaIndex (1,6,8),true,(12831/100000)⟩,
   ⟨areaIndex (4,6,7),true,(108737/1000000)⟩, ⟨areaIndex (3,6,7),true,(81213/500000)⟩, ⟨areaIndex (4,6,7),true,(26951/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 60,[31, 20, 98],⟨areaIndex (1,5,7),true,(346441/1000000)⟩⟩, .regular ⟨.polynomial 61,[18, 117, 11],⟨areaIndex (2,3,6),true,(432001/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[122, 115, 29],⟨areaIndex (2,4,8),true,(70459/200000)⟩⟩, .regular ⟨.polynomial 63,[123, 45, 43],⟨areaIndex (2,4,9),true,(5869/15625)⟩⟩,
   .regular ⟨.polynomial 64,[22, 117, 30],⟨areaIndex (2,5,8),true,(404693/1000000)⟩⟩, .regular ⟨.polynomial 65,[23, 47, 44],⟨areaIndex (2,5,9),true,(100181/250000)⟩⟩,
   .regular ⟨.polynomial 66,[122, 119, 13],⟨areaIndex (2,6,8),true,(56337/200000)⟩⟩, .regular ⟨.polynomial 67,[123, 49, 104],⟨areaIndex (2,6,9),true,(147369/500000)⟩⟩,
   .regular ⟨.polynomial 68,[118, 114, 52],⟨areaIndex (3,4,6),true,(158253/500000)⟩⟩, .regular ⟨.polynomial 69,[116, 115, 25],⟨areaIndex (3,5,6),true,(159889/500000)⟩⟩,
   .regular ⟨.polynomial 70,[117, 114, 35],⟨areaIndex (3,5,9),true,(326769/1000000)⟩⟩, .support 71 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [8, 76] ⟨areaIndex (4,6,8),true,(188183/1000000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(188183/1000000)⟩, ⟨areaIndex (3,5,9),true,(326769/1000000)⟩, ⟨areaIndex (3,5,6),true,(159889/500000)⟩,
   ⟨areaIndex (3,4,6),true,(158253/500000)⟩, ⟨areaIndex (2,6,9),true,(147369/500000)⟩, ⟨areaIndex (2,6,8),true,(56337/200000)⟩,
   ⟨areaIndex (2,5,9),true,(100181/250000)⟩, ⟨areaIndex (2,5,8),true,(404693/1000000)⟩, ⟨areaIndex (2,4,9),true,(5869/15625)⟩,
   ⟨areaIndex (2,4,8),true,(70459/200000)⟩, ⟨areaIndex (2,3,6),true,(432001/1000000)⟩, ⟨areaIndex (1,5,7),true,(346441/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 72,[124],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[109, 30, 25, 165, 159, 60, 125],⟨areaIndex (4,5,7),true,(51113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[108, 132, 37, 71, 19, 134, 0],⟨areaIndex (4,6,7),true,(131187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[109, 133, 38, 72, 158, 11, 63],⟨areaIndex (4,6,9),true,(250303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[109, 129, 45, 168, 22, 138, 120],⟨areaIndex (3,7,9),true,(62709/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[108, 124, 20, 69, 173, 149, 16],⟨areaIndex (1,7,8),true,(137573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[109, 125, 21, 70, 24, 7],⟨areaIndex (3,8,9),true,(93893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[109, 2, 157, 31, 180, 20, 154],⟨areaIndex (1,2,7),true,(155897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 6,3,9, true⟩,[109, 5, 41, 33, 26, 129, 3],⟨areaIndex (3,6,9),true,(213563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,4, false⟩,[109, 9, 161, 34, 109],⟨areaIndex (0,4,6),false,(132913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,0,5, true⟩,[109, 6, 24, 35, 168, 163],⟨areaIndex (0,5,6),true,(31857/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,1,2, false⟩,[110, 7, 25, 36, 184, 23, 158],⟨areaIndex (1,2,6),true,(232317/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(232317/1000000)⟩, ⟨areaIndex (0,5,6),true,(31857/250000)⟩, ⟨areaIndex (0,4,6),false,(132913/500000)⟩,
   ⟨areaIndex (3,6,9),true,(213563/1000000)⟩, ⟨areaIndex (1,2,7),true,(155897/1000000)⟩, ⟨areaIndex (3,8,9),true,(93893/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(137573/1000000)⟩, ⟨areaIndex (3,7,9),true,(62709/500000)⟩, ⟨areaIndex (4,6,9),true,(250303/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(131187/1000000)⟩, ⟨areaIndex (4,5,7),true,(51113/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 6,2,5, true⟩,[111, 8, 26, 37, 118, 71, 18],⟨areaIndex (2,5,6),false,(231443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 6,3,4, true⟩,[112, 9, 27, 38, 117, 87],⟨areaIndex (3,4,6),false,(455101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,3,5, true⟩,[113, 10, 28, 39, 117, 138, 86],⟨areaIndex (3,5,6),false,(4471/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[114, 67, 165, 32, 182, 156],⟨areaIndex (1,7,9),true,(104367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,3, false⟩,[113, 44, 168, 5, 188, 161, 78],⟨areaIndex (1,3,6),true,(68449/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[114, 45, 169, 6, 185, 28, 11],⟨areaIndex (1,6,7),true,(71363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[113, 127, 168, 51, 8, 117],⟨areaIndex (0,4,7),false,(279479/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,2,9, false⟩,[114, 128, 169, 52, 181, 23],⟨areaIndex (2,7,9),true,(27981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,3,4, false⟩,[115, 129, 170, 53, 181, 23, 141],⟨areaIndex (3,4,7),true,(185299/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[116, 130, 171, 54, 176, 17],⟨areaIndex (4,7,9),true,(191151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[117, 131, 172, 55, 175, 56],⟨areaIndex (5,7,9),true,(35141/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[117, 52, 167, 15, 43, 28, 141],⟨areaIndex (6,7,8),true,(129091/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(129091/1000000)⟩, ⟨areaIndex (5,7,9),true,(35141/200000)⟩, ⟨areaIndex (4,7,9),true,(191151/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(185299/500000)⟩, ⟨areaIndex (2,7,9),true,(27981/250000)⟩, ⟨areaIndex (0,4,7),false,(279479/500000)⟩,
   ⟨areaIndex (1,6,7),true,(71363/500000)⟩, ⟨areaIndex (1,3,6),true,(68449/250000)⟩, ⟨areaIndex (1,7,9),true,(104367/1000000)⟩,
   ⟨areaIndex (3,5,6),false,(4471/10000)⟩, ⟨areaIndex (3,4,6),false,(455101/1000000)⟩, ⟨areaIndex (2,5,6),false,(231443/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[116, 27, 166, 7, 194, 184, 182],⟨areaIndex (0,5,6),true,(77877/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,6, true⟩,[115, 20, 9, 169, 194, 61, 39],⟨areaIndex (0,6,7),true,(75099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,3,5, false⟩,[112, 135, 10, 8, 171, 28, 27],⟨areaIndex (3,5,7),true,(203371/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[112, 6, 159, 56, 200, 199, 198],⟨areaIndex (0,1,7),true,(107411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[113, 7, 160, 57, 158, 30, 143],⟨areaIndex (5,6,7),true,(118163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,6, false⟩,[114, 151, 38, 164, 159, 31, 144],⟨areaIndex (5,6,8),true,(1177/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[108, 68, 155, 60, 164, 31, 23],⟨areaIndex (3,7,9),true,(32547/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,6), 7,4,8, true⟩,[107, 140, 11, 159, 40, 31, 142],⟨areaIndex (4,7,8),true,(1689/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,6), 7,5,8, true⟩,[108, 141, 12, 160, 39, 2, 69],⟨areaIndex (5,7,8),true,(205971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,7,9, false⟩,[19, 33, 151, 155, 2, 11, 142],⟨areaIndex (7,8,9),true,(64217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,4, false⟩,[19, 4, 152, 153, 138, 192, 24],⟨areaIndex (0,4,8),false,(507897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,7, false⟩,[20, 5, 153, 154, 59, 51, 9],⟨areaIndex (0,7,8),true,(188213/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(188213/1000000)⟩, ⟨areaIndex (0,4,8),false,(507897/1000000)⟩, ⟨areaIndex (7,8,9),true,(64217/500000)⟩,
   ⟨areaIndex (5,7,8),true,(205971/1000000)⟩, ⟨areaIndex (4,7,8),true,(1689/10000)⟩, ⟨areaIndex (3,7,9),true,(32547/250000)⟩,
   ⟨areaIndex (5,6,8),true,(1177/6250)⟩, ⟨areaIndex (5,6,7),true,(118163/1000000)⟩, ⟨areaIndex (0,1,7),true,(107411/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(203371/500000)⟩, ⟨areaIndex (0,6,7),true,(75099/500000)⟩, ⟨areaIndex (0,5,6),true,(77877/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,1,3, false⟩,[21, 6, 154, 155, 181, 19],⟨areaIndex (1,3,8),true,(7009/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,3, false⟩,[22, 7, 155, 156, 175, 47],⟨areaIndex (2,3,8),true,(242261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,4, false⟩,[23, 8, 156, 157, 123, 97, 87],⟨areaIndex (2,4,8),false,(213349/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,5, false⟩,[24, 9, 157, 158, 38, 169],⟨areaIndex (2,5,8),false,(510331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,6, false⟩,[25, 10, 158, 159, 123, 27],⟨areaIndex (2,6,8),false,(444129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[26, 11, 159, 160, 175, 47, 45],⟨areaIndex (2,8,9),true,(198971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,3,7, true⟩,[27, 12, 160, 161, 15, 64],⟨areaIndex (3,7,8),true,(118391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,3,9, true⟩,[28, 13, 161, 162, 44, 34],⟨areaIndex (3,8,9),true,(14049/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,4,6, true⟩,[29, 14, 162, 163, 30, 159],⟨areaIndex (4,6,8),false,(61607/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,5,6, true⟩,[30, 15, 163, 164, 30],⟨areaIndex (5,6,8),false,(2611/10000)⟩⟩,
   .regular ⟨.polynomial 73,[43, 155],⟨areaIndex (0,4,9),true,(731037/1000000)⟩⟩, .regular ⟨.polynomial 74,[18, 156],⟨areaIndex (0,5,9),true,(718013/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(718013/1000000)⟩, ⟨areaIndex (0,4,9),true,(731037/1000000)⟩, ⟨areaIndex (5,6,8),false,(2611/10000)⟩,
   ⟨areaIndex (4,6,8),false,(61607/250000)⟩, ⟨areaIndex (3,8,9),true,(14049/125000)⟩, ⟨areaIndex (3,7,8),true,(118391/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(198971/1000000)⟩, ⟨areaIndex (2,6,8),false,(444129/1000000)⟩, ⟨areaIndex (2,5,8),false,(510331/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(213349/500000)⟩, ⟨areaIndex (2,3,8),true,(242261/1000000)⟩, ⟨areaIndex (1,3,8),true,(7009/31250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 75,[45, 157],⟨areaIndex (1,4,9),true,(731037/1000000)⟩⟩, .regular ⟨.polynomial 76,[174, 6],⟨areaIndex (2,3,4),true,(718241/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[74, 200, 19],⟨areaIndex (0,3,9),true,(1132/3125)⟩⟩, .regular ⟨.polynomial 78,[26, 203, 21],⟨areaIndex (0,5,8),true,(218537/500000)⟩⟩,
   .regular ⟨.polynomial 0,[26, 202, 161],⟨areaIndex (0,6,9),true,(168099/500000)⟩⟩, .regular ⟨.polynomial 79,[17, 203, 19],⟨areaIndex (0,8,9),true,(409647/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[42, 196, 103],⟨areaIndex (1,2,4),true,(481181/1000000)⟩⟩, .regular ⟨.polynomial 81,[43, 98, 185],⟨areaIndex (1,2,5),true,(452451/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[200, 40, 25],⟨areaIndex (1,3,9),true,(65511/200000)⟩⟩, .regular ⟨.polynomial 83,[39, 41, 166],⟨areaIndex (1,6,9),true,(340093/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[20, 65, 177],⟨areaIndex (2,3,5),true,(369977/500000)⟩⟩, .regular ⟨.polynomial 85,[191, 184, 27],⟨areaIndex (2,4,8),true,(3549/10000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(3549/10000)⟩, ⟨areaIndex (2,3,5),true,(369977/500000)⟩, ⟨areaIndex (1,6,9),true,(340093/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(65511/200000)⟩, ⟨areaIndex (1,2,5),true,(452451/1000000)⟩, ⟨areaIndex (1,2,4),true,(481181/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(409647/1000000)⟩, ⟨areaIndex (0,6,9),true,(168099/500000)⟩, ⟨areaIndex (0,5,8),true,(218537/500000)⟩,
   ⟨areaIndex (0,3,9),true,(1132/3125)⟩, ⟨areaIndex (2,3,4),true,(718241/1000000)⟩, ⟨areaIndex (1,4,9),true,(731037/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 85,[21, 192, 185],⟨areaIndex (4,7,8),false,(120349/500000)⟩⟩, .regular ⟨.polynomial 86,[193, 41, 39],⟨areaIndex (2,4,9),true,(15843/40000)⟩⟩,
   .regular ⟨.polynomial 87,[92, 42, 39],⟨areaIndex (2,5,9),true,(409093/1000000)⟩⟩, .regular ⟨.polynomial 88,[191, 188, 39],⟨areaIndex (2,6,8),true,(315091/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[192, 44, 173],⟨areaIndex (2,6,9),true,(74481/250000)⟩⟩, .regular ⟨.polynomial 90,[187, 183, 65],⟨areaIndex (3,4,6),true,(374183/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[188, 22, 177],⟨areaIndex (3,4,9),true,(37299/125000)⟩⟩, .regular ⟨.polynomial 92,[186, 185, 37],⟨areaIndex (3,5,6),true,(4679/12500)⟩⟩,
   .regular ⟨.polynomial 93,[187, 24, 105],⟨areaIndex (3,5,9),true,(346161/1000000)⟩⟩, .regular ⟨.polynomial 2,[234, 16, 231, 94, 168],⟨areaIndex (0,2,6),true,(30949/125000)⟩⟩,
   .regular ⟨.polynomial 94,[119, 195, 202, 6, 31],⟨areaIndex (2,6,7),true,(20529/200000)⟩⟩, .regular ⟨.polynomial 95,[203, 29, 9, 196, 32],⟨areaIndex (2,7,9),true,(129691/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(129691/1000000)⟩, ⟨areaIndex (2,6,7),true,(20529/200000)⟩, ⟨areaIndex (0,2,6),true,(30949/125000)⟩,
   ⟨areaIndex (3,5,9),true,(346161/1000000)⟩, ⟨areaIndex (3,5,6),true,(4679/12500)⟩, ⟨areaIndex (3,4,9),true,(37299/125000)⟩,
   ⟨areaIndex (3,4,6),true,(374183/1000000)⟩, ⟨areaIndex (2,6,9),true,(74481/250000)⟩, ⟨areaIndex (2,6,8),true,(315091/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(409093/1000000)⟩, ⟨areaIndex (2,4,9),true,(15843/40000)⟩, ⟨areaIndex (4,7,8),false,(120349/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 96,[55, 5, 15, 6, 164],⟨areaIndex (3,6,9),true,(229341/1000000)⟩⟩, .regular ⟨.polynomial 97,[14, 191, 83, 192, 58],⟨areaIndex (2,3,8),true,(9751/40000)⟩⟩,
   .regular ⟨.polynomial 98,[193, 1, 5, 192, 59],⟨areaIndex (3,8,9),true,(29927/250000)⟩⟩, .regular ⟨.polynomial 10,[246, 9, 236, 217, 167],⟨areaIndex (0,4,6),true,(118403/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[234, 187, 29, 189, 41],⟨areaIndex (4,5,9),true,(150887/1000000)⟩⟩, .regular ⟨.polynomial 99,[126, 190, 17, 192, 32],⟨areaIndex (2,4,5),true,(96379/500000)⟩⟩,
   .regular ⟨.polynomial 100,[208, 9, 15, 10, 77],⟨areaIndex (5,6,9),true,(204327/1000000)⟩⟩, .regular ⟨.polynomial 101,[194, 46, 192, 50, 33],⟨areaIndex (4,5,7),true,(115451/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[55, 198, 232, 12, 34],⟨areaIndex (0,3,6),true,(47201/250000)⟩⟩, .regular ⟨.polynomial 103,[211, 81, 17, 196, 35],⟨areaIndex (2,4,6),true,(89629/500000)⟩⟩,
   .regular ⟨.polynomial 104,[30, 200, 234, 201, 36],⟨areaIndex (0,3,8),true,(47201/250000)⟩⟩, .regular ⟨.polynomial 105,[9, 196, 23, 202, 43],⟨areaIndex (3,4,8),true,(109099/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(109099/1000000)⟩, ⟨areaIndex (0,3,8),true,(47201/250000)⟩, ⟨areaIndex (2,4,6),true,(89629/500000)⟩,
   ⟨areaIndex (0,3,6),true,(47201/250000)⟩, ⟨areaIndex (4,5,7),true,(115451/1000000)⟩, ⟨areaIndex (5,6,9),true,(204327/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(96379/500000)⟩, ⟨areaIndex (4,5,9),true,(150887/1000000)⟩, ⟨areaIndex (0,4,6),true,(118403/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(29927/250000)⟩, ⟨areaIndex (2,3,8),true,(9751/40000)⟩, ⟨areaIndex (3,6,9),true,(229341/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 15,[24, 202, 20, 0, 39],⟨areaIndex (2,3,8),true,(136717/500000)⟩⟩, .regular ⟨.polynomial 16,[252, 63, 235, 36, 184],⟨areaIndex (1,7,9),true,(2781/25000)⟩⟩,
   .regular ⟨.polynomial 20,[38, 195, 236, 7, 181],⟨areaIndex (5,7,9),true,(37341/200000)⟩⟩, .regular ⟨.polynomial 106,[200, 36, 198, 247, 10, 4, 191],⟨areaIndex (5,8,9),true,(98/625)⟩⟩,
   .regular ⟨.polynomial 107,[59, 41, 197, 246, 1, 12, 69],⟨areaIndex (5,6,9),true,(209563/1000000)⟩⟩, .regular ⟨.polynomial 108,[39, 36, 23, 251, 7, 38, 188],⟨areaIndex (2,3,6),true,(237407/500000)⟩⟩,
   .regular ⟨.polynomial 109,[12, 37, 205, 252, 220, 43, 186],⟨areaIndex (2,4,6),true,(184359/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 241, 11, 253, 223, 43, 190],⟨areaIndex (2,5,7),true,(13491/100000)⟩⟩,
   .regular ⟨.polynomial 110,[14, 38, 205, 254, 32, 44, 191],⟨areaIndex (2,5,8),true,(421543/1000000)⟩⟩, .regular ⟨.polynomial 32,[225, 56, 218, 239, 33, 237, 187],⟨areaIndex (4,7,8),true,(185011/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[226, 57, 219, 240, 34, 238, 33],⟨areaIndex (1,2,3),true,(253253/500000)⟩⟩, .regular ⟨.polynomial 33,[3, 58, 220, 240, 2, 239, 189],⟨areaIndex (5,7,8),true,(54737/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(54737/250000)⟩, ⟨areaIndex (1,2,3),true,(253253/500000)⟩, ⟨areaIndex (4,7,8),true,(185011/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(421543/1000000)⟩, ⟨areaIndex (2,5,7),true,(13491/100000)⟩, ⟨areaIndex (2,4,6),true,(184359/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(237407/500000)⟩, ⟨areaIndex (5,6,9),true,(209563/1000000)⟩, ⟨areaIndex (5,8,9),true,(98/625)⟩,
   ⟨areaIndex (5,7,9),true,(37341/200000)⟩, ⟨areaIndex (1,7,9),true,(2781/25000)⟩, ⟨areaIndex (2,3,8),true,(136717/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[205, 261, 246, 5, 43, 228, 175],⟨areaIndex (0,6,7),true,(156871/1000000)⟩⟩, .regular ⟨.polynomial 39,[206, 42, 11, 6, 39, 229, 176],⟨areaIndex (1,6,7),true,(77093/500000)⟩⟩,
   .regular ⟨.polynomial 111,[30, 38, 216, 20, 217, 7, 183],⟨areaIndex (5,6,8),true,(25043/125000)⟩⟩, .regular ⟨.polynomial 112,[33, 224, 217, 231, 15, 28, 54],⟨areaIndex (2,3,7),true,(110877/500000)⟩⟩,
   .regular ⟨.polynomial 113,[215, 225, 1, 232, 213, 29, 55],⟨areaIndex (2,5,7),true,(149443/1000000)⟩⟩, .regular ⟨.polynomial 114,[23, 219, 214, 11, 41, 33, 61],⟨areaIndex (3,4,6),true,(23873/62500)⟩⟩,
   .regular ⟨.polynomial 115,[1, 27, 6, 236, 227, 33, 62],⟨areaIndex (3,7,9),true,(138037/1000000)⟩⟩, .regular ⟨.polynomial 46,[275, 218, 263, 245, 273, 1, 194],⟨areaIndex (0,4,6),true,(24293/200000)⟩⟩,
   .regular ⟨.polynomial 116,[9, 217, 249, 44, 48, 20, 103],⟨areaIndex (1,4,8),true,(210571/500000)⟩⟩, .regular ⟨.polynomial 117,[37, 45, 235, 21, 15, 218, 104],⟨areaIndex (4,6,8),true,(206339/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[22, 236, 46, 38, 21, 221, 191],⟨areaIndex (5,6,8),true,(40189/200000)⟩⟩, .regular ⟨.polynomial 119,[55, 216, 19, 10, 53, 78, 203],⟨areaIndex (6,7,8),true,(16703/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(16703/125000)⟩, ⟨areaIndex (5,6,8),true,(40189/200000)⟩, ⟨areaIndex (4,6,8),true,(206339/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(210571/500000)⟩, ⟨areaIndex (0,4,6),true,(24293/200000)⟩, ⟨areaIndex (3,7,9),true,(138037/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(23873/62500)⟩, ⟨areaIndex (2,5,7),true,(149443/1000000)⟩, ⟨areaIndex (2,3,7),true,(110877/500000)⟩,
   ⟨areaIndex (5,6,8),true,(25043/125000)⟩, ⟨areaIndex (1,6,7),true,(77093/500000)⟩, ⟨areaIndex (0,6,7),true,(156871/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 120,[30, 0, 221, 37, 48, 79, 68],⟨areaIndex (4,6,7),true,(151351/1000000)⟩⟩, .regular ⟨.polynomial 121,[42, 261, 62, 227, 58, 3, 213],⟨areaIndex (6,8,9),true,(26369/125000)⟩⟩,
   .regular ⟨.polynomial 122,[32, 0, 223, 45, 50, 21, 70],⟨areaIndex (4,6,9),true,(279707/1000000)⟩⟩, .regular ⟨.polynomial 123,[61, 220, 9, 39, 20, 8, 194],⟨areaIndex (4,7,9),true,(41819/200000)⟩⟩,
   .regular ⟨.polynomial 124,[8, 264, 6],⟨areaIndex (0,4,8),true,(105201/250000)⟩⟩, .regular ⟨.polynomial 125,[9, 60, 2],⟨areaIndex (0,4,9),true,(73737/100000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 264, 223],⟨areaIndex (0,6,9),true,(342871/1000000)⟩⟩, .regular ⟨.polynomial 126,[78, 10, 31],⟨areaIndex (1,3,4),true,(754529/1000000)⟩⟩,
   .regular ⟨.polynomial 127,[258, 18, 7],⟨areaIndex (1,4,7),true,(398537/1000000)⟩⟩, .regular ⟨.polynomial 128,[19, 31, 226],⟨areaIndex (1,6,9),true,(179213/500000)⟩⟩,
   .regular ⟨.polynomial 62,[250, 243, 24],⟨areaIndex (2,4,8),true,(371011/1000000)⟩⟩, .regular ⟨.polynomial 63,[251, 47, 7],⟨areaIndex (2,4,9),true,(215893/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(215893/500000)⟩, ⟨areaIndex (2,4,8),true,(371011/1000000)⟩, ⟨areaIndex (1,6,9),true,(179213/500000)⟩,
   ⟨areaIndex (1,4,7),true,(398537/1000000)⟩, ⟨areaIndex (1,3,4),true,(754529/1000000)⟩, ⟨areaIndex (0,6,9),true,(342871/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(73737/100000)⟩, ⟨areaIndex (0,4,8),true,(105201/250000)⟩, ⟨areaIndex (4,7,9),true,(41819/200000)⟩,
   ⟨areaIndex (4,6,9),true,(279707/1000000)⟩, ⟨areaIndex (6,8,9),true,(26369/125000)⟩, ⟨areaIndex (4,6,7),true,(151351/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 68,[36, 238, 14],⟨areaIndex (3,4,6),true,(204219/500000)⟩⟩, .regular ⟨.polynomial 129,[37, 46, 232],⟨areaIndex (3,4,9),true,(321807/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[241, 240, 15],⟨areaIndex (3,5,6),true,(77389/200000)⟩⟩, .support 71 ⟨areaIndex (2,4,8), areaIndex (2,6,8), areaIndex (4,6,8), (1023/1000)⟩ [4, 82] ⟨areaIndex (4,6,8),true,(104969/500000)⟩,
   .regular ⟨.polynomial 130,[46],⟨areaIndex (2,3,4),false,(403621/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[231, 255, 100, 55, 11, 5, 48],⟨areaIndex (4,6,9),true,(72287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 6,0,9, true⟩,[230, 5, 22, 45, 228, 225],⟨areaIndex (0,6,9),false,(377399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[231, 43, 14, 44, 99, 271, 10],⟨areaIndex (1,7,8),true,(83163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[93, 4, 280, 24, 300, 12, 91],⟨areaIndex (1,3,6),true,(151319/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[94, 5, 281, 25, 101, 12, 1],⟨areaIndex (1,6,7),true,(21851/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 6,5,9, false⟩,[229, 4, 15, 26, 226, 53],⟨areaIndex (5,6,9),false,(324279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,9, false⟩,[4, 240, 281, 34, 298, 13],⟨areaIndex (1,7,9),true,(61199/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(61199/500000)⟩, ⟨areaIndex (5,6,9),false,(324279/1000000)⟩, ⟨areaIndex (1,6,7),true,(21851/125000)⟩,
   ⟨areaIndex (1,3,6),true,(151319/500000)⟩, ⟨areaIndex (1,7,8),true,(83163/500000)⟩, ⟨areaIndex (0,6,9),false,(377399/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(72287/250000)⟩, ⟨areaIndex (2,3,4),false,(403621/500000)⟩, ⟨areaIndex (4,6,8),true,(104969/500000)⟩,
   ⟨areaIndex (3,5,6),true,(77389/200000)⟩, ⟨areaIndex (3,4,9),true,(321807/1000000)⟩, ⟨areaIndex (3,4,6),true,(204219/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,5,6, true⟩,[5, 241, 282, 35, 107, 1],⟨areaIndex (5,6,7),false,(63039/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,1,9, true⟩,[225, 12, 275, 4, 223, 220],⟨areaIndex (1,6,9),false,(88383/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,3,4, false⟩,[0, 243, 2, 4, 18, 13, 12],⟨areaIndex (3,4,7),true,(218433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[10, 0, 267, 35, 265, 12, 250],⟨areaIndex (5,6,7),true,(7929/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(7929/62500)⟩, ⟨areaIndex (3,4,7),true,(218433/500000)⟩, ⟨areaIndex (1,6,9),false,(88383/200000)⟩,
   ⟨areaIndex (5,6,7),false,(63039/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 3)
    (index := areaIndex (5,6,7)) (low := (7929/62500))
    (high := (63039/500000)) hb18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhhllStage1
