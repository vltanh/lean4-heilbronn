module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmHLp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((379167/1000000),(298691/500000)), ((74899/500000),(201211/500000)), ((128883/200000),(435821/500000)), ((708227/1000000),(907/1000)), ((128883/200000),(435821/500000)), ((156357/200000),(1)), ((209879/1000000),(280723/500000)), ((38627/200000),(46831/100000)), ((620947/1000000),(389321/500000)), ((393313/1000000),(280821/500000)), ((34353/200000),(70551/200000)), ((88821/125000),(89103/100000)), ((163701/200000),(1)), ((182517/1000000),(464093/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,3,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,7) true,
   Bracket.fact (0,6,8) true, Bracket.fact (1,7,9) false, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (6,7,9) false, Bracket.fact (6,8,9) false, Bracket.fact (2,6,8) false,
   Bracket.fact (1,5,6) false, Bracket.fact (0,6,9) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(282812030631/1000000000000)⟩, ⟨areaIndex (4,5,7),false,(264406935027/500000000000)⟩, ⟨areaIndex (3,7,9),false,(274617454599/1000000000000)⟩,
   ⟨areaIndex (3,5,7),false,(548938929/1000000000)⟩, ⟨areaIndex (2,5,9),false,(130930698119/200000000000)⟩, ⟨areaIndex (2,4,5),false,(435821/500000)⟩,
   ⟨areaIndex (2,3,9),false,(51523057511/200000000000)⟩, ⟨areaIndex (2,3,5),false,(188013881/200000000)⟩, ⟨areaIndex (1,8,9),false,(753546137121/1000000000000)⟩,
   ⟨areaIndex (1,5,9),false,(459861101607/500000000000)⟩, ⟨areaIndex (1,5,8),false,(16821575597/50000000000)⟩, ⟨areaIndex (1,3,9),false,(307978447783/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(493034393/500000000)⟩, ⟨areaIndex (1,2,3),false,(163678127/250000000)⟩, ⟨areaIndex (0,5,9),false,(620833/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(43800388983/200000000000)⟩, ⟨areaIndex (0,4,9),false,(7922413993/10000000000)⟩, ⟨areaIndex (0,4,5),false,(270572058893/500000000000)⟩,
   ⟨areaIndex (0,3,9),false,(724483/1000000)⟩, ⟨areaIndex (0,3,7),false,(111287644689/250000000000)⟩, ⟨areaIndex (0,2,9),false,(102297713813/200000000000)⟩,
   ⟨areaIndex (0,2,7),false,(113572056291/250000000000)⟩, ⟨areaIndex (0,2,5),false,(270572058893/500000000000)⟩, ⟨areaIndex (0,2,4),false,(435821/500000)⟩,
   ⟨areaIndex (0,2,3),false,(216814513189/250000000000)⟩, ⟨areaIndex (0,1,9),false,(288707787189/500000000000)⟩, ⟨areaIndex (0,1,8),false,(339737987271/1000000000000)⟩,
   ⟨areaIndex (0,1,7),false,(114948233681/250000000000)⟩, ⟨areaIndex (0,1,5),false,(124918428763/500000000000)⟩, ⟨areaIndex (0,1,3),false,(180494773699/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(279/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(15132388013/125000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(15801451083/100000000000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(458696870693/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(179417189441/250000000000)⟩, ⟨areaIndex (2,3,4),true,(64179/500000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(329117371211/1000000000000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(52505541967/125000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(188045910631/250000000000)⟩, ⟨areaIndex (1,3,4),true,(8599773/50000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(114504489641/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(33185486811/250000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(114770826753/1000000000000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(337340444039/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(10711488247/25000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,7,9) true false
      [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12])] (282812030631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (264406935027/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (274617454599/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (548938929/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (130930698119/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (435821/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (51523057511/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (188013881/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (753546137121/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (459861101607/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (16821575597/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (307978447783/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (493034393/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (163678127/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (620833/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (43800388983/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (7922413993/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (270572058893/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (724483/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (111287644689/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (102297713813/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (113572056291/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (270572058893/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (435821/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (216814513189/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (288707787189/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (339737987271/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (114948233681/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (124918428763/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (180494773699/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,7,8) false true
      [((1),[8, 11]), ((-1),[8]), ((-1),[4, 11]), ((-1),[9, 10]), ((1),[4, 9]), ((1),[10])] (15132388013/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,8,9) true true
      [((-1),[10, 13]), ((1),[3, 10]), ((1),[13]), ((1),[11, 12]), ((-1),[11]), ((-1),[3, 12])] (15801451083/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (458696870693/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (179417189441/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (64179/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (329117371211/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (52505541967/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (188045910631/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (8599773/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (114504489641/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (33185486811/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (114770826753/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (337340444039/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (10711488247/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,9) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,8) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,7) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (3,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨6,0,2,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 2 1 3 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 2 1 6 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 0 2 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 0 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 0 7 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 3 2 4 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 5 6 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 6 7 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 7 0 2 6 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 5 8 0 1 3 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 6 7 0 2 3 4

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,1,6,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,2,5,6)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,2,6,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,3,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,5,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,7,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,2,3,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,5,6,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,5,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,6,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (3,5,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (4,5,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (5,6,7,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (6,7,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((1),[(0,2,7),(0,2,5)]), ((-1023/1000),[(0,2,7)]), ((-1023/1000),[(2,5,7)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 7) (c := 8) (d := 5) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,6,7)]), ((-1),[(4,6,7)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,2,5) 6

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (3,6,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨0,2,5,6,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨6,0,2,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨9,0,2,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 0 8 2 3 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 9 2 3 6 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 9 2 5 7 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 1 6 0 5 7 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 1 7 0 2 3 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 5 0 3 4 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 6 7 2 3 4 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,2,6,7)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,3,5,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,7,8,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (3,5,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (0,3,5) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (1,2,4) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (2,3,6) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (2,5,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (2,8,9) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨9,3,5,6,7⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 0 9 1 2 4 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 4 8 2 3 5 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (1,2,4,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (3,6,7,9)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .fan (0,3,9) 7

def clause77 : Clause := [(relation77.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 79, 70],⟨areaIndex (2,6,9),false,(325489/1000000)⟩⟩, .regular ⟨.polynomial 1,[74, 70, 35],⟨areaIndex (0,5,9),true,(37563/125000)⟩⟩,
   .regular ⟨.polynomial 1,[16, 71, 36],⟨areaIndex (0,5,7),false,(434833/1000000)⟩⟩, .regular ⟨.polynomial 2,[54, 51, 40],⟨areaIndex (2,4,8),true,(307059/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 45, 39],⟨areaIndex (3,7,8),false,(362939/1000000)⟩⟩, .regular ⟨.polynomial 4,[46, 44, 38],⟨areaIndex (3,5,9),true,(172007/500000)⟩⟩,
   .regular ⟨.polynomial 5,[90, 67, 89, 68, 35],⟨areaIndex (1,7,8),true,(11069/62500)⟩⟩, .regular ⟨.polynomial 6,[88, 58, 85, 63, 30],⟨areaIndex (2,3,7),true,(115131/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[89, 2, 83, 61, 15],⟨areaIndex (0,3,9),true,(281567/1000000)⟩⟩, .regular ⟨.polynomial 8,[73, 44, 68, 50, 12],⟨areaIndex (1,5,8),true,(183191/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[74, 43, 68, 51, 20],⟨areaIndex (3,5,9),true,(399769/1000000)⟩⟩, .regular ⟨.polynomial 10,[90, 47, 81, 61, 10],⟨areaIndex (0,5,6),true,(106289/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(106289/1000000)⟩, ⟨areaIndex (3,5,9),true,(399769/1000000)⟩, ⟨areaIndex (1,5,8),true,(183191/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(281567/1000000)⟩, ⟨areaIndex (2,3,7),true,(115131/1000000)⟩, ⟨areaIndex (1,7,8),true,(11069/62500)⟩,
   ⟨areaIndex (3,5,9),true,(172007/500000)⟩, ⟨areaIndex (3,7,8),false,(362939/1000000)⟩, ⟨areaIndex (2,4,8),true,(307059/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(434833/1000000)⟩, ⟨areaIndex (0,5,9),true,(37563/125000)⟩, ⟨areaIndex (2,6,9),false,(325489/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[96, 4, 90, 74, 31],⟨areaIndex (1,2,7),true,(65223/500000)⟩⟩, .regular ⟨.polynomial 12,[74, 48, 6, 54, 23],⟨areaIndex (3,7,8),true,(16507/100000)⟩⟩,
   .regular ⟨.polynomial 13,[68, 49, 62, 55, 9],⟨areaIndex (2,5,8),true,(141367/1000000)⟩⟩, .regular ⟨.polynomial 14,[97, 49, 84, 73, 29],⟨areaIndex (1,7,9),true,(72877/500000)⟩⟩,
   .regular ⟨.polynomial 15,[7, 50, 85, 5, 30],⟨areaIndex (3,7,9),true,(102063/1000000)⟩⟩, .regular ⟨.polynomial 16,[82, 95, 61, 106, 79, 97, 41],⟨areaIndex (1,4,7),true,(5589/40000)⟩⟩,
   .regular ⟨.polynomial 17,[75, 95, 50, 107, 2, 97, 39],⟨areaIndex (1,6,9),true,(13249/125000)⟩⟩, .regular ⟨.polynomial 18,[99, 81, 70, 107, 97, 84, 32],⟨areaIndex (0,4,7),true,(7273/31250)⟩⟩,
   .regular ⟨.polynomial 19,[54, 108, 89, 84, 18, 82, 31],⟨areaIndex (0,5,7),true,(22363/100000)⟩⟩, .regular ⟨.polynomial 20,[51, 109, 89, 83, 90, 82, 32],⟨areaIndex (0,7,8),true,(34047/200000)⟩⟩,
   .regular ⟨.polynomial 21,[73, 83, 70, 87, 18, 84, 35],⟨areaIndex (4,7,8),true,(63857/500000)⟩⟩, .regular ⟨.polynomial 22,[55, 87, 57, 86, 59, 85, 34],⟨areaIndex (5,6,7),true,(84867/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(84867/500000)⟩, ⟨areaIndex (4,7,8),true,(63857/500000)⟩, ⟨areaIndex (0,7,8),true,(34047/200000)⟩,
   ⟨areaIndex (0,5,7),true,(22363/100000)⟩, ⟨areaIndex (0,4,7),true,(7273/31250)⟩, ⟨areaIndex (1,6,9),true,(13249/125000)⟩,
   ⟨areaIndex (1,4,7),true,(5589/40000)⟩, ⟨areaIndex (3,7,9),true,(102063/1000000)⟩, ⟨areaIndex (1,7,9),true,(72877/500000)⟩,
   ⟨areaIndex (2,5,8),true,(141367/1000000)⟩, ⟨areaIndex (3,7,8),true,(16507/100000)⟩, ⟨areaIndex (1,2,7),true,(65223/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[54, 87, 55, 86, 56, 85, 35],⟨areaIndex (6,7,8),true,(59793/500000)⟩⟩, .regular ⟨.polynomial 24,[104, 9, 95, 12, 102, 82, 52],⟨areaIndex (2,6,9),true,(112297/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[114, 61, 88, 98, 110, 67, 36],⟨areaIndex (0,3,7),true,(221271/1000000)⟩⟩, .regular ⟨.polynomial 26,[83, 98, 103, 76, 107, 67, 51],⟨areaIndex (4,6,7),true,(102419/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[113, 98, 9],⟨areaIndex (0,1,9),true,(36499/125000)⟩⟩, .regular ⟨.polynomial 28,[108, 17, 79],⟨areaIndex (0,2,5),true,(292289/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[109, 100, 4],⟨areaIndex (0,2,9),true,(298297/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 100, 14],⟨areaIndex (0,3,9),true,(208167/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 101, 66],⟨areaIndex (0,5,9),true,(40963/100000)⟩⟩, .regular ⟨.polynomial 32,[11, 102, 63],⟨areaIndex (0,8,9),true,(71247/200000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 96, 26],⟨areaIndex (1,2,3),true,(338577/1000000)⟩⟩, .regular ⟨.polynomial 34,[95, 92, 11],⟨areaIndex (1,5,7),true,(177867/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(177867/500000)⟩, ⟨areaIndex (1,2,3),true,(338577/1000000)⟩, ⟨areaIndex (0,8,9),true,(71247/200000)⟩,
   ⟨areaIndex (0,5,9),true,(40963/100000)⟩, ⟨areaIndex (0,3,9),true,(208167/500000)⟩, ⟨areaIndex (0,2,9),true,(298297/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(292289/1000000)⟩, ⟨areaIndex (0,1,9),true,(36499/125000)⟩, ⟨areaIndex (4,6,7),true,(102419/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(221271/1000000)⟩, ⟨areaIndex (2,6,9),true,(112297/1000000)⟩, ⟨areaIndex (6,7,8),true,(59793/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[46, 94, 69],⟨areaIndex (1,8,9),true,(56321/125000)⟩⟩, .regular ⟨.polynomial 36,[29, 86, 77],⟨areaIndex (2,3,6),true,(301131/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[89, 86, 15],⟨areaIndex (2,4,8),true,(156857/500000)⟩⟩, .regular ⟨.polynomial 38,[42, 41, 73],⟨areaIndex (3,5,9),false,(730557/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[41, 40, 74],⟨areaIndex (4,5,9),false,(359313/500000)⟩⟩, .regular ⟨.polynomial 40,[17, 75, 73],⟨areaIndex (5,6,9),true,(177867/500000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 74, 72],⟨areaIndex (6,8,9),true,(152793/500000)⟩⟩, .support 42 ⟨areaIndex (0,2,7), areaIndex (0,2,5), areaIndex (2,5,7), (1023/1000)⟩ [121, 65] ⟨areaIndex (2,5,7),true,(26283/200000)⟩,
   .regular ⟨.polynomial 43,[89],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[72, 102, 116, 130, 14, 111, 92],⟨areaIndex (2,6,9),true,(33631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[70, 38, 19, 124, 120, 7, 89],⟨areaIndex (4,7,8),true,(2333/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[70, 98, 27, 125, 15, 100, 89],⟨areaIndex (3,7,9),true,(63749/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(63749/500000)⟩, ⟨areaIndex (4,7,8),true,(2333/15625)⟩, ⟨areaIndex (2,6,9),true,(33631/250000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,7),true,(26283/200000)⟩, ⟨areaIndex (6,8,9),true,(152793/500000)⟩,
   ⟨areaIndex (5,6,9),true,(177867/500000)⟩, ⟨areaIndex (4,5,9),false,(359313/500000)⟩, ⟨areaIndex (3,5,9),false,(730557/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(156857/500000)⟩, ⟨areaIndex (2,3,6),true,(301131/1000000)⟩, ⟨areaIndex (1,8,9),true,(56321/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[68, 2, 118, 127, 18, 15],⟨areaIndex (0,5,6),true,(15953/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,3,9, false⟩,[69, 3, 119, 128, 67, 55],⟨areaIndex (3,6,9),false,(507869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[67, 88, 122, 124, 134, 32, 14],⟨areaIndex (1,7,8),true,(200783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[65, 85, 120, 30, 79, 76],⟨areaIndex (0,1,7),false,(441849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[66, 86, 121, 31, 138, 61],⟨areaIndex (1,5,7),false,(126049/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[67, 87, 122, 32, 24, 111],⟨areaIndex (1,7,9),true,(1477/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[67, 46, 116, 41, 141, 134, 130],⟨areaIndex (0,4,7),true,(49689/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,7, true⟩,[67, 96, 45, 116, 139, 74, 52],⟨areaIndex (0,7,8),false,(372459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,8, false⟩,[3, 32, 113, 116, 82, 128, 0],⟨areaIndex (0,6,8),false,(294963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[65, 87, 3, 6, 122, 100, 99],⟨areaIndex (3,4,7),true,(102749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,7, true⟩,[13, 99, 43, 112, 136, 77, 55],⟨areaIndex (0,7,8),false,(182841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[14, 100, 44, 113, 28, 77, 73],⟨areaIndex (0,8,9),false,(567193/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(567193/1000000)⟩, ⟨areaIndex (0,7,8),false,(182841/500000)⟩, ⟨areaIndex (3,4,7),true,(102749/1000000)⟩,
   ⟨areaIndex (0,6,8),false,(294963/1000000)⟩, ⟨areaIndex (0,7,8),false,(372459/1000000)⟩, ⟨areaIndex (0,4,7),true,(49689/200000)⟩,
   ⟨areaIndex (1,7,9),true,(1477/10000)⟩, ⟨areaIndex (1,5,7),false,(126049/200000)⟩, ⟨areaIndex (0,1,7),false,(441849/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(200783/1000000)⟩, ⟨areaIndex (3,6,9),false,(507869/1000000)⟩, ⟨areaIndex (0,5,6),true,(15953/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[63, 95, 46, 101, 22, 110, 109],⟨areaIndex (2,6,8),true,(128261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[11, 93, 13, 101, 26, 128, 127],⟨areaIndex (1,2,7),true,(137969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[63, 97, 15, 100, 142, 32, 140],⟨areaIndex (0,2,8),true,(44467/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[64, 98, 16, 101, 115, 19],⟨areaIndex (2,5,8),true,(145161/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[135, 36],⟨areaIndex (0,2,4),true,(702269/1000000)⟩⟩, .regular ⟨.polynomial 45,[144, 16, 115],⟨areaIndex (0,2,5),true,(39203/125000)⟩⟩,
   .regular ⟨.polynomial 0,[145, 136, 20],⟨areaIndex (0,2,9),true,(80131/250000)⟩⟩, .regular ⟨.polynomial 46,[5, 129, 59],⟨areaIndex (1,2,3),true,(3461/10000)⟩⟩,
   .regular ⟨.polynomial 2,[119, 116, 21],⟨areaIndex (2,4,8),true,(20957/62500)⟩⟩, .regular ⟨.polynomial 47,[109, 21, 101],⟨areaIndex (3,6,9),true,(156749/500000)⟩⟩,
   .regular ⟨.polynomial 48,[4, 140, 149, 37, 90],⟨areaIndex (0,5,6),true,(131503/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 124, 4, 127, 95],⟨areaIndex (2,4,9),true,(61373/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(61373/500000)⟩, ⟨areaIndex (0,5,6),true,(131503/1000000)⟩, ⟨areaIndex (3,6,9),true,(156749/500000)⟩,
   ⟨areaIndex (2,4,8),true,(20957/62500)⟩, ⟨areaIndex (1,2,3),true,(3461/10000)⟩, ⟨areaIndex (0,2,9),true,(80131/250000)⟩,
   ⟨areaIndex (0,2,5),true,(39203/125000)⟩, ⟨areaIndex (0,2,4),true,(702269/1000000)⟩, ⟨areaIndex (2,5,8),true,(145161/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(44467/125000)⟩, ⟨areaIndex (1,2,7),true,(137969/1000000)⟩, ⟨areaIndex (2,6,8),true,(128261/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[151, 29, 142, 11, 15],⟨areaIndex (2,6,9),true,(136789/1000000)⟩⟩, .regular ⟨.polynomial 51,[147, 106, 39, 111, 88],⟨areaIndex (4,8,9),true,(190769/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[135, 109, 23, 115, 84],⟨areaIndex (3,7,8),true,(34323/200000)⟩⟩, .regular ⟨.polynomial 52,[136, 108, 38, 116, 85],⟨areaIndex (3,8,9),true,(240663/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 106, 145, 122, 16],⟨areaIndex (2,7,9),true,(98301/1000000)⟩⟩, .regular ⟨.polynomial 16,[142, 155, 19, 166, 139, 12, 101],⟨areaIndex (1,4,7),true,(141657/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[134, 150, 123, 15, 133, 152, 83],⟨areaIndex (0,3,8),true,(64111/500000)⟩⟩, .regular ⟨.polynomial 55,[41, 148, 119, 12, 71, 149, 97],⟨areaIndex (2,6,7),true,(94579/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[115, 13, 128, 47, 16, 149, 20],⟨areaIndex (2,5,7),true,(143521/1000000)⟩⟩, .regular ⟨.polynomial 19,[115, 169, 150, 145, 48, 143, 92],⟨areaIndex (0,5,7),true,(120053/500000)⟩⟩,
   .regular ⟨.polynomial 20,[112, 170, 48, 144, 151, 143, 93],⟨areaIndex (0,7,8),true,(181897/1000000)⟩⟩, .regular ⟨.polynomial 22,[115, 147, 117, 146, 41, 145, 94],⟨areaIndex (5,6,7),true,(4533/25000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(4533/25000)⟩, ⟨areaIndex (0,7,8),true,(181897/1000000)⟩, ⟨areaIndex (0,5,7),true,(120053/500000)⟩,
   ⟨areaIndex (2,5,7),true,(143521/1000000)⟩, ⟨areaIndex (2,6,7),true,(94579/1000000)⟩, ⟨areaIndex (0,3,8),true,(64111/500000)⟩,
   ⟨areaIndex (1,4,7),true,(141657/1000000)⟩, ⟨areaIndex (2,7,9),true,(98301/1000000)⟩, ⟨areaIndex (3,8,9),true,(240663/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(34323/200000)⟩, ⟨areaIndex (4,8,9),true,(190769/1000000)⟩, ⟨areaIndex (2,6,9),true,(136789/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[114, 147, 41, 146, 116, 145, 95],⟨areaIndex (6,7,8),true,(309/2500)⟩⟩, .regular ⟨.polynomial 57,[119, 170, 154, 145, 52, 142, 82],⟨areaIndex (1,6,9),true,(12739/100000)⟩⟩,
   .regular ⟨.polynomial 58,[140, 170, 7, 24, 23, 148, 110],⟨areaIndex (1,7,8),true,(206109/1000000)⟩⟩, .regular ⟨.polynomial 59,[163, 23, 130, 21, 161, 142, 92],⟨areaIndex (0,3,8),true,(6607/50000)⟩⟩,
   .regular ⟨.polynomial 60,[144, 4, 133, 8, 140, 128, 43],⟨areaIndex (4,6,7),true,(106517/1000000)⟩⟩, .regular ⟨.polynomial 27,[174, 159, 3],⟨areaIndex (0,1,9),true,(31339/100000)⟩⟩,
   .regular ⟨.polynomial 28,[169, 19, 140],⟨areaIndex (0,2,5),true,(317503/1000000)⟩⟩, .regular ⟨.polynomial 61,[170, 162, 11],⟨areaIndex (0,2,7),true,(280579/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[171, 162, 19],⟨areaIndex (0,2,9),true,(322789/1000000)⟩⟩, .regular ⟨.polynomial 62,[5, 165, 134],⟨areaIndex (0,3,5),true,(15907/50000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 163, 128],⟨areaIndex (0,5,9),true,(213053/500000)⟩⟩, .regular ⟨.polynomial 32,[12, 164, 125],⟨areaIndex (0,8,9),true,(367897/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(367897/1000000)⟩, ⟨areaIndex (0,5,9),true,(213053/500000)⟩, ⟨areaIndex (0,3,5),true,(15907/50000)⟩,
   ⟨areaIndex (0,2,9),true,(322789/1000000)⟩, ⟨areaIndex (0,2,7),true,(280579/1000000)⟩, ⟨areaIndex (0,2,5),true,(317503/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(31339/100000)⟩, ⟨areaIndex (4,6,7),true,(106517/1000000)⟩, ⟨areaIndex (0,3,8),true,(6607/50000)⟩,
   ⟨areaIndex (1,7,8),true,(206109/1000000)⟩, ⟨areaIndex (1,6,9),true,(12739/100000)⟩, ⟨areaIndex (6,7,8),true,(309/2500)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 36,[88, 16, 136],⟨areaIndex (2,3,6),true,(30271/100000)⟩⟩, .regular ⟨.polynomial 63,[145, 20, 127],⟨areaIndex (2,8,9),true,(284301/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[139, 22, 131],⟨areaIndex (3,5,9),true,(426663/1000000)⟩⟩, .regular ⟨.polynomial 40,[15, 133, 131],⟨areaIndex (5,6,9),true,(9183/25000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 132, 130],⟨areaIndex (6,8,9),true,(387/1250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,0,8, false⟩,[49, 158, 172, 186, 127, 42],⟨areaIndex (0,6,8),false,(283253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[50, 159, 173, 187, 9, 168, 25],⟨areaIndex (2,6,9),true,(142481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[127, 95, 76, 11, 177, 34, 146],⟨areaIndex (4,7,8),true,(154823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[127, 155, 49, 12, 185, 160],⟨areaIndex (2,3,7),true,(28841/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[125, 2, 175, 184, 14, 10],⟨areaIndex (0,5,6),true,(33801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[126, 3, 176, 185, 129, 34],⟨areaIndex (2,4,6),false,(532357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,5,9, false⟩,[127, 4, 177, 186, 121, 111],⟨areaIndex (5,6,9),false,(263101/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,6,9),false,(263101/500000)⟩, ⟨areaIndex (2,4,6),false,(532357/1000000)⟩, ⟨areaIndex (0,5,6),true,(33801/250000)⟩,
   ⟨areaIndex (2,3,7),true,(28841/250000)⟩, ⟨areaIndex (4,7,8),true,(154823/1000000)⟩, ⟨areaIndex (2,6,9),true,(142481/1000000)⟩,
   ⟨areaIndex (0,6,8),false,(283253/1000000)⟩, ⟨areaIndex (6,8,9),true,(387/1250)⟩, ⟨areaIndex (5,6,9),true,(9183/25000)⟩,
   ⟨areaIndex (3,5,9),true,(426663/1000000)⟩, ⟨areaIndex (2,8,9),true,(284301/1000000)⟩, ⟨areaIndex (2,3,6),true,(30271/100000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,2,9, false⟩,[48, 138, 177, 25, 15, 10],⟨areaIndex (2,7,9),true,(99541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[122, 4, 171, 47, 196, 44, 185],⟨areaIndex (0,4,7),true,(62423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[65, 151, 46, 164, 17, 128, 124],⟨areaIndex (0,8,9),false,(282341/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[4, 22, 31, 162, 164, 153, 41],⟨areaIndex (3,7,9),true,(131519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[115, 147, 37, 153, 15, 162, 32],⟨areaIndex (2,6,8),true,(32199/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[73, 146, 37, 154, 19, 18],⟨areaIndex (0,5,8),true,(47371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[64, 146, 2, 154, 46, 181, 180],⟨areaIndex (1,2,7),true,(139347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[116, 150, 11, 153, 167, 34],⟨areaIndex (2,5,8),true,(14729/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[75, 149, 42, 154, 51, 25, 23],⟨areaIndex (0,2,8),true,(367981/1000000)⟩⟩, .regular ⟨.polynomial 44,[188, 28],⟨areaIndex (0,2,4),true,(706367/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[197, 12, 168],⟨areaIndex (0,2,5),true,(80301/250000)⟩⟩, .regular ⟨.polynomial 0,[198, 189, 16],⟨areaIndex (0,2,9),true,(328481/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(328481/1000000)⟩, ⟨areaIndex (0,2,5),true,(80301/250000)⟩, ⟨areaIndex (0,2,4),true,(706367/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(367981/1000000)⟩, ⟨areaIndex (2,5,8),true,(14729/100000)⟩, ⟨areaIndex (1,2,7),true,(139347/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(47371/500000)⟩, ⟨areaIndex (2,6,8),true,(32199/250000)⟩, ⟨areaIndex (3,7,9),true,(131519/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(282341/500000)⟩, ⟨areaIndex (0,4,7),true,(62423/250000)⟩, ⟨areaIndex (2,7,9),true,(99541/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 65,[32, 6, 161],⟨areaIndex (0,3,5),true,(159941/500000)⟩⟩, .regular ⟨.polynomial 66,[6, 43, 172],⟨areaIndex (1,2,4),true,(93501/250000)⟩⟩,
   .regular ⟨.polynomial 67,[17, 42, 162],⟨areaIndex (2,3,6),true,(302943/1000000)⟩⟩, .regular ⟨.polynomial 2,[174, 171, 19],⟨areaIndex (2,4,8),true,(340823/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[43, 15, 158],⟨areaIndex (2,5,9),true,(168031/500000)⟩⟩, .regular ⟨.polynomial 69,[173, 16, 155],⟨areaIndex (2,8,9),true,(285541/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[166, 14, 158],⟨areaIndex (3,6,9),true,(317519/1000000)⟩⟩, .regular ⟨.polynomial 48,[8, 197, 206, 32, 147],⟨areaIndex (0,5,6),true,(135877/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 181, 8, 184, 152],⟨areaIndex (2,4,9),true,(124363/1000000)⟩⟩, .regular ⟨.polynomial 70,[8, 162, 34, 170, 89],⟨areaIndex (0,5,8),true,(23741/250000)⟩⟩,
   .regular ⟨.polynomial 50,[209, 29, 200, 17, 28],⟨areaIndex (2,6,9),true,(143937/1000000)⟩⟩, .regular ⟨.polynomial 12,[192, 166, 44, 172, 141],⟨areaIndex (3,7,8),true,(5409/31250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(5409/31250)⟩, ⟨areaIndex (2,6,9),true,(143937/1000000)⟩, ⟨areaIndex (0,5,8),true,(23741/250000)⟩,
   ⟨areaIndex (2,4,9),true,(124363/1000000)⟩, ⟨areaIndex (0,5,6),true,(135877/1000000)⟩, ⟨areaIndex (3,6,9),true,(317519/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(285541/1000000)⟩, ⟨areaIndex (2,5,9),true,(168031/500000)⟩, ⟨areaIndex (2,4,8),true,(340823/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(302943/1000000)⟩, ⟨areaIndex (1,2,4),true,(93501/250000)⟩, ⟨areaIndex (0,3,5),true,(159941/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 53,[12, 162, 201, 6, 21],⟨areaIndex (2,7,9),true,(50563/500000)⟩⟩, .regular ⟨.polynomial 71,[34, 165, 6, 167, 25],⟨areaIndex (3,7,9),true,(5261/40000)⟩⟩,
   .regular ⟨.polynomial 16,[199, 42, 76, 223, 196, 16, 158],⟨areaIndex (1,4,7),true,(142409/1000000)⟩⟩, .regular ⟨.polynomial 72,[13, 204, 186, 45, 0, 15, 151],⟨areaIndex (1,2,7),true,(69869/500000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 205, 176, 16, 31, 206, 154],⟨areaIndex (2,6,7),true,(95863/1000000)⟩⟩, .regular ⟨.polynomial 56,[172, 17, 185, 42, 21, 206, 26],⟨areaIndex (2,5,7),true,(74267/500000)⟩⟩,
   .regular ⟨.polynomial 19,[172, 226, 207, 202, 43, 200, 149],⟨areaIndex (0,5,7),true,(121297/500000)⟩⟩, .regular ⟨.polynomial 20,[169, 227, 43, 201, 208, 200, 150],⟨areaIndex (0,7,8),true,(183657/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[172, 204, 174, 203, 40, 202, 151],⟨areaIndex (5,6,7),true,(183069/1000000)⟩⟩, .regular ⟨.polynomial 57,[175, 226, 210, 201, 46, 198, 138],⟨areaIndex (1,6,9),true,(65457/500000)⟩⟩,
   .regular ⟨.polynomial 58,[196, 226, 54, 6, 25, 204, 166],⟨areaIndex (1,7,8),true,(41663/200000)⟩⟩, .regular ⟨.polynomial 59,[219, 27, 186, 24, 217, 198, 148],⟨areaIndex (0,3,8),true,(133273/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(133273/1000000)⟩, ⟨areaIndex (1,7,8),true,(41663/200000)⟩, ⟨areaIndex (1,6,9),true,(65457/500000)⟩,
   ⟨areaIndex (5,6,7),true,(183069/1000000)⟩, ⟨areaIndex (0,7,8),true,(183657/1000000)⟩, ⟨areaIndex (0,5,7),true,(121297/500000)⟩,
   ⟨areaIndex (2,5,7),true,(74267/500000)⟩, ⟨areaIndex (2,6,7),true,(95863/1000000)⟩, ⟨areaIndex (1,2,7),true,(69869/500000)⟩,
   ⟨areaIndex (1,4,7),true,(142409/1000000)⟩, ⟨areaIndex (3,7,9),true,(5261/40000)⟩, ⟨areaIndex (2,7,9),true,(50563/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 73,[45, 20, 19, 187, 197, 182, 99],⟨areaIndex (4,8,9),true,(204321/1000000)⟩⟩, .regular ⟨.polynomial 25,[233, 180, 207, 15, 229, 186, 155],⟨areaIndex (0,3,7),true,(110907/500000)⟩⟩,
   .regular ⟨.polynomial 60,[202, 5, 191, 9, 198, 186, 101],⟨areaIndex (4,6,7),true,(106897/1000000)⟩⟩, .regular ⟨.polynomial 27,[232, 217, 5],⟨areaIndex (0,1,9),true,(158457/500000)⟩⟩,
   .regular ⟨.polynomial 28,[227, 20, 198],⟨areaIndex (0,2,5),true,(321877/1000000)⟩⟩, .regular ⟨.polynomial 61,[228, 220, 12],⟨areaIndex (0,2,7),true,(281863/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[229, 220, 19],⟨areaIndex (0,2,9),true,(329937/1000000)⟩⟩, .regular ⟨.polynomial 62,[7, 21, 192],⟨areaIndex (0,3,5),true,(321237/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 221, 186],⟨areaIndex (0,5,9),true,(214297/500000)⟩⟩, .regular ⟨.polynomial 32,[13, 222, 183],⟨areaIndex (0,8,9),true,(369657/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[18, 19, 205],⟨areaIndex (1,2,4),true,(375147/1000000)⟩⟩, .regular ⟨.polynomial 63,[203, 22, 185],⟨areaIndex (2,8,9),true,(143563/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(143563/500000)⟩, ⟨areaIndex (1,2,4),true,(375147/1000000)⟩, ⟨areaIndex (0,8,9),true,(369657/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(214297/500000)⟩, ⟨areaIndex (0,3,5),true,(321237/1000000)⟩, ⟨areaIndex (0,2,9),true,(329937/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(281863/1000000)⟩, ⟨areaIndex (0,2,5),true,(321877/1000000)⟩, ⟨areaIndex (0,1,9),true,(158457/500000)⟩,
   ⟨areaIndex (4,6,7),true,(106897/1000000)⟩, ⟨areaIndex (0,3,7),true,(110907/500000)⟩, ⟨areaIndex (4,8,9),true,(204321/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 75,[196, 22, 188],⟨areaIndex (3,6,9),true,(12701/40000)⟩⟩, .regular ⟨.polynomial 40,[16, 191, 189],⟨areaIndex (5,6,9),true,(369069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[106, 215, 229, 243, 7, 224, 25],⟨areaIndex (2,6,9),true,(7229/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[183, 54, 13, 9, 233, 35, 202],⟨areaIndex (4,7,8),true,(4887/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[183, 211, 50, 10, 241, 216],⟨areaIndex (2,3,7),true,(115553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[181, 2, 231, 240, 12, 8],⟨areaIndex (0,5,6),true,(34113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[182, 3, 232, 241, 185, 33],⟨areaIndex (2,4,6),false,(532063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, false⟩,[52, 193, 232, 23, 12, 7],⟨areaIndex (2,7,9),true,(50813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[177, 3, 226, 28, 251, 46, 240],⟨areaIndex (0,4,7),true,(125167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[120, 206, 49, 219, 14, 183, 179],⟨areaIndex (0,8,9),false,(563949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[3, 19, 29, 217, 219, 208, 9],⟨areaIndex (3,7,9),true,(26449/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[170, 202, 35, 208, 15, 28],⟨areaIndex (0,5,8),true,(47761/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(47761/500000)⟩, ⟨areaIndex (3,7,9),true,(26449/200000)⟩, ⟨areaIndex (0,8,9),false,(563949/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(125167/500000)⟩, ⟨areaIndex (2,7,9),true,(50813/500000)⟩, ⟨areaIndex (2,4,6),false,(532063/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(34113/250000)⟩, ⟨areaIndex (2,3,7),true,(115553/1000000)⟩, ⟨areaIndex (4,7,8),true,(4887/31250)⟩,
   ⟨areaIndex (2,6,9),true,(7229/50000)⟩, ⟨areaIndex (5,6,9),true,(369069/1000000)⟩, ⟨areaIndex (3,6,9),true,(12701/40000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[169, 203, 8, 206, 220, 30],⟨areaIndex (2,5,8),true,(37043/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[128, 202, 24, 207, 51, 20, 18],⟨areaIndex (0,2,8),true,(186339/500000)⟩⟩,
   .regular ⟨.polynomial 44,[241, 23],⟨areaIndex (0,2,4),true,(706747/1000000)⟩⟩, .regular ⟨.polynomial 45,[250, 9, 221],⟨areaIndex (0,2,5),true,(80613/250000)⟩⟩,
   .regular ⟨.polynomial 0,[251, 242, 13],⟨areaIndex (0,2,9),true,(16529/50000)⟩⟩, .regular ⟨.polynomial 65,[29, 5, 214],⟨areaIndex (0,3,5),true,(64359/200000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 37, 214],⟨areaIndex (2,3,6),true,(9513/31250)⟩⟩, .regular ⟨.polynomial 2,[226, 223, 15],⟨areaIndex (2,4,8),true,(21399/62500)⟩⟩,
   .regular ⟨.polynomial 68,[38, 12, 210],⟨areaIndex (2,5,9),true,(8579/25000)⟩⟩, .regular ⟨.polynomial 69,[225, 13, 207],⟨areaIndex (2,8,9),true,(143813/500000)⟩⟩,
   .regular ⟨.polynomial 47,[218, 11, 210],⟨areaIndex (3,6,9),true,(63649/200000)⟩⟩, .regular ⟨.polynomial 48,[7, 249, 258, 26, 199],⟨areaIndex (0,5,6),true,(34139/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(34139/250000)⟩, ⟨areaIndex (3,6,9),true,(63649/200000)⟩, ⟨areaIndex (2,8,9),true,(143813/500000)⟩,
   ⟨areaIndex (2,5,9),true,(8579/25000)⟩, ⟨areaIndex (2,4,8),true,(21399/62500)⟩, ⟨areaIndex (2,3,6),true,(9513/31250)⟩,
   ⟨areaIndex (0,3,5),true,(64359/200000)⟩, ⟨areaIndex (0,2,9),true,(16529/50000)⟩, ⟨areaIndex (0,2,5),true,(80613/250000)⟩,
   ⟨areaIndex (0,2,4),true,(706747/1000000)⟩, ⟨areaIndex (0,2,8),true,(186339/500000)⟩, ⟨areaIndex (2,5,8),true,(37043/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 49,[9, 233, 7, 236, 204],⟨areaIndex (2,4,9),true,(62357/500000)⟩⟩, .regular ⟨.polynomial 76,[7, 216, 42, 222, 184],⟨areaIndex (0,5,8),true,(95617/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[243, 217, 39, 223, 192],⟨areaIndex (3,7,8),true,(173697/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 213, 252, 5, 17],⟨areaIndex (2,7,9),true,(101947/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[249, 34, 126, 273, 246, 13, 208],⟨areaIndex (1,4,7),true,(28541/200000)⟩⟩, .regular ⟨.polynomial 72,[30, 254, 236, 37, 0, 12, 201],⟨areaIndex (1,2,7),true,(70393/500000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 255, 226, 13, 25, 256, 204],⟨areaIndex (2,6,7),true,(48173/500000)⟩⟩, .regular ⟨.polynomial 56,[222, 14, 235, 34, 18, 256, 21],⟨areaIndex (2,5,7),true,(149629/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[222, 276, 257, 252, 35, 250, 199],⟨areaIndex (0,5,7),true,(24297/100000)⟩⟩, .regular ⟨.polynomial 20,[219, 277, 35, 251, 258, 250, 200],⟨areaIndex (0,7,8),true,(183923/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[222, 254, 224, 253, 32, 252, 201],⟨areaIndex (5,6,7),true,(183333/1000000)⟩⟩, .regular ⟨.polynomial 57,[225, 276, 260, 251, 38, 248, 188],⟨areaIndex (1,6,9),true,(65723/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(65723/500000)⟩, ⟨areaIndex (5,6,7),true,(183333/1000000)⟩, ⟨areaIndex (0,7,8),true,(183923/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(24297/100000)⟩, ⟨areaIndex (2,5,7),true,(149629/1000000)⟩, ⟨areaIndex (2,6,7),true,(48173/500000)⟩,
   ⟨areaIndex (1,2,7),true,(70393/500000)⟩, ⟨areaIndex (1,4,7),true,(28541/200000)⟩, ⟨areaIndex (2,7,9),true,(101947/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(173697/1000000)⟩, ⟨areaIndex (0,5,8),true,(95617/1000000)⟩, ⟨areaIndex (2,4,9),true,(62357/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 58,[246, 276, 48, 6, 22, 254, 216],⟨areaIndex (1,7,8),true,(209163/1000000)⟩⟩, .regular ⟨.polynomial 59,[269, 24, 236, 21, 267, 248, 198],⟨areaIndex (0,3,8),true,(6677/50000)⟩⟩,
   .regular ⟨.polynomial 73,[95, 18, 17, 237, 247, 232, 149],⟨areaIndex (4,8,9),true,(205783/1000000)⟩⟩, .regular ⟨.polynomial 25,[283, 230, 257, 13, 279, 236, 205],⟨areaIndex (0,3,7),true,(44399/200000)⟩⟩,
   .regular ⟨.polynomial 60,[252, 5, 241, 9, 248, 236, 151],⟨areaIndex (4,6,7),true,(106983/1000000)⟩⟩, .regular ⟨.polynomial 27,[282, 267, 5],⟨areaIndex (0,1,9),true,(158723/500000)⟩⟩,
   .regular ⟨.polynomial 28,[277, 18, 248],⟨areaIndex (0,2,5),true,(80639/250000)⟩⟩, .regular ⟨.polynomial 61,[278, 270, 12],⟨areaIndex (0,2,7),true,(141173/500000)⟩⟩,
   .regular ⟨.polynomial 62,[6, 18, 241],⟨areaIndex (0,3,5),true,(322157/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 270, 235],⟨areaIndex (0,5,9),true,(42897/100000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 271, 232],⟨areaIndex (0,8,9),true,(369923/1000000)⟩⟩, .regular ⟨.polynomial 74,[17, 18, 254],⟨areaIndex (1,2,4),true,(376491/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(376491/1000000)⟩, ⟨areaIndex (0,8,9),true,(369923/1000000)⟩, ⟨areaIndex (0,5,9),true,(42897/100000)⟩,
   ⟨areaIndex (0,3,5),true,(322157/1000000)⟩, ⟨areaIndex (0,2,7),true,(141173/500000)⟩, ⟨areaIndex (0,2,5),true,(80639/250000)⟩,
   ⟨areaIndex (0,1,9),true,(158723/500000)⟩, ⟨areaIndex (4,6,7),true,(106983/1000000)⟩, ⟨areaIndex (0,3,7),true,(44399/200000)⟩,
   ⟨areaIndex (4,8,9),true,(205783/1000000)⟩, ⟨areaIndex (0,3,8),true,(6677/50000)⟩, ⟨areaIndex (1,7,8),true,(209163/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 63,[252, 20, 234],⟨areaIndex (2,8,9),true,(287947/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 239, 237],⟨areaIndex (5,6,9),true,(369333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[154, 263, 277, 291, 33, 272, 22],⟨areaIndex (2,6,9),true,(18111/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[231, 46, 11, 7, 281, 31, 250],⟨areaIndex (4,7,8),true,(31367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[231, 259, 43, 8, 289, 264],⟨areaIndex (2,3,7),true,(14453/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[229, 2, 279, 288, 10, 7],⟨areaIndex (0,5,6),true,(34161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[230, 3, 280, 289, 233, 29],⟨areaIndex (2,4,6),false,(531999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, false⟩,[45, 241, 280, 21, 38, 6],⟨areaIndex (2,7,9),true,(51/500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[225, 3, 274, 26, 299, 41, 288],⟨areaIndex (0,4,7),true,(25041/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[168, 254, 44, 267, 40, 231, 227],⟨areaIndex (0,8,9),false,(563883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[3, 17, 27, 265, 267, 256, 35],⟨areaIndex (3,7,9),true,(1059/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[218, 250, 32, 256, 14, 26],⟨areaIndex (0,5,8),true,(47871/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(47871/500000)⟩, ⟨areaIndex (3,7,9),true,(1059/8000)⟩, ⟨areaIndex (0,8,9),false,(563883/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(25041/100000)⟩, ⟨areaIndex (2,7,9),true,(51/500)⟩, ⟨areaIndex (2,4,6),false,(531999/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(34161/250000)⟩, ⟨areaIndex (2,3,7),true,(14453/125000)⟩, ⟨areaIndex (4,7,8),true,(31367/200000)⟩,
   ⟨areaIndex (2,6,9),true,(18111/125000)⟩, ⟨areaIndex (5,6,9),true,(369333/1000000)⟩, ⟨areaIndex (2,8,9),true,(287947/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[217, 251, 8, 254, 268, 28],⟨areaIndex (2,5,8),true,(29673/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[176, 250, 22, 255, 46, 18, 44],⟨areaIndex (0,2,8),true,(373313/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[289, 21],⟨areaIndex (0,2,4),true,(706833/1000000)⟩⟩, .regular ⟨.polynomial 45,[298, 9, 269],⟨areaIndex (0,2,5),true,(80661/250000)⟩⟩,
   .regular ⟨.polynomial 0,[299, 290, 13],⟨areaIndex (0,2,9),true,(41361/125000)⟩⟩, .regular ⟨.polynomial 65,[27, 5, 262],⟨areaIndex (0,3,5),true,(161141/500000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 35, 262],⟨areaIndex (2,3,6),true,(30497/100000)⟩⟩, .regular ⟨.polynomial 2,[274, 271, 15],⟨areaIndex (2,4,8),true,(68567/200000)⟩⟩,
   .regular ⟨.polynomial 69,[272, 12, 254],⟨areaIndex (2,8,9),true,(36/125)⟩⟩, .regular ⟨.polynomial 47,[265, 10, 257],⟨areaIndex (3,6,9),true,(2547/8000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 296, 305, 24, 246],⟨areaIndex (0,5,6),true,(6833/50000)⟩⟩, .regular ⟨.polynomial 49,[8, 280, 6, 283, 251],⟨areaIndex (2,4,9),true,(124769/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(124769/1000000)⟩, ⟨areaIndex (0,5,6),true,(6833/50000)⟩, ⟨areaIndex (3,6,9),true,(2547/8000)⟩,
   ⟨areaIndex (2,8,9),true,(36/125)⟩, ⟨areaIndex (2,4,8),true,(68567/200000)⟩, ⟨areaIndex (2,3,6),true,(30497/100000)⟩,
   ⟨areaIndex (0,3,5),true,(161141/500000)⟩, ⟨areaIndex (0,2,9),true,(41361/125000)⟩, ⟨areaIndex (0,2,5),true,(80661/250000)⟩,
   ⟨areaIndex (0,2,4),true,(706833/1000000)⟩, ⟨areaIndex (0,2,8),true,(373313/1000000)⟩, ⟨areaIndex (2,5,8),true,(29673/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 76,[6, 263, 39, 269, 231],⟨areaIndex (0,5,8),true,(95763/1000000)⟩⟩, .regular ⟨.polynomial 12,[290, 264, 36, 270, 239],⟨areaIndex (3,7,8),true,(43483/250000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 260, 299, 5, 16],⟨areaIndex (2,7,9),true,(102071/1000000)⟩⟩, .regular ⟨.polynomial 16,[296, 31, 173, 320, 293, 12, 255],⟨areaIndex (1,4,7),true,(14281/100000)⟩⟩,
   .regular ⟨.polynomial 72,[28, 301, 283, 34, 0, 11, 248],⟨areaIndex (1,2,7),true,(70553/500000)⟩⟩, .regular ⟨.polynomial 55,[10, 302, 273, 12, 24, 303, 251],⟨areaIndex (2,6,7),true,(19293/200000)⟩⟩,
   .regular ⟨.polynomial 56,[269, 13, 282, 32, 17, 303, 20],⟨areaIndex (2,5,7),true,(149791/1000000)⟩⟩, .regular ⟨.polynomial 19,[269, 323, 304, 299, 33, 297, 246],⟨areaIndex (0,5,7),true,(121513/500000)⟩⟩,
   .regular ⟨.polynomial 20,[266, 324, 33, 298, 305, 297, 247],⟨areaIndex (0,7,8),true,(183963/1000000)⟩⟩, .regular ⟨.polynomial 22,[269, 301, 271, 300, 31, 299, 248],⟨areaIndex (5,6,7),true,(183373/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[292, 322, 44, 5, 20, 300, 262],⟨areaIndex (1,7,8),true,(209323/1000000)⟩⟩, .regular ⟨.polynomial 59,[315, 22, 282, 19, 313, 294, 244],⟨areaIndex (0,3,8),true,(13359/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(13359/100000)⟩, ⟨areaIndex (1,7,8),true,(209323/1000000)⟩, ⟨areaIndex (5,6,7),true,(183373/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(183963/1000000)⟩, ⟨areaIndex (0,5,7),true,(121513/500000)⟩, ⟨areaIndex (2,5,7),true,(149791/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(19293/200000)⟩, ⟨areaIndex (1,2,7),true,(70553/500000)⟩, ⟨areaIndex (1,4,7),true,(14281/100000)⟩,
   ⟨areaIndex (2,7,9),true,(102071/1000000)⟩, ⟨areaIndex (3,7,8),true,(43483/250000)⟩, ⟨areaIndex (0,5,8),true,(95763/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 25,[328, 275, 302, 11, 324, 281, 250],⟨areaIndex (0,3,7),true,(44407/200000)⟩⟩, .regular ⟨.polynomial 60,[297, 3, 286, 7, 293, 281, 196],⟨areaIndex (4,6,7),true,(107001/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[321, 15, 292],⟨areaIndex (0,2,5),true,(16133/50000)⟩⟩, .regular ⟨.polynomial 61,[322, 314, 9],⟨areaIndex (0,2,7),true,(56493/200000)⟩⟩,
   .regular ⟨.polynomial 62,[4, 15, 285],⟨areaIndex (0,3,5),true,(322353/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 314, 279],⟨areaIndex (0,5,9),true,(214513/500000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 315, 276],⟨areaIndex (0,8,9),true,(369963/1000000)⟩⟩, .regular ⟨.polynomial 63,[295, 16, 277],⟨areaIndex (2,8,9),true,(288071/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 282, 280],⟨areaIndex (5,6,9),true,(369373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[197, 306, 320, 334, 28, 315, 18],⟨areaIndex (2,6,9),true,(144979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[274, 41, 9, 6, 324, 26, 293],⟨areaIndex (4,7,8),true,(78481/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[274, 302, 38, 7, 332, 307],⟨areaIndex (2,3,7),true,(57821/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(57821/500000)⟩, ⟨areaIndex (4,7,8),true,(78481/500000)⟩, ⟨areaIndex (2,6,9),true,(144979/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(369373/1000000)⟩, ⟨areaIndex (2,8,9),true,(288071/1000000)⟩, ⟨areaIndex (0,8,9),true,(369963/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(214513/500000)⟩, ⟨areaIndex (0,3,5),true,(322353/1000000)⟩, ⟨areaIndex (0,2,7),true,(56493/200000)⟩,
   ⟨areaIndex (0,2,5),true,(16133/50000)⟩, ⟨areaIndex (4,6,7),true,(107001/1000000)⟩, ⟨areaIndex (0,3,7),true,(44407/200000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[272, 2, 322, 331, 9, 6],⟨areaIndex (0,5,6),true,(136673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[273, 3, 323, 332, 276, 25],⟨areaIndex (2,4,6),false,(531989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, false⟩,[40, 284, 323, 17, 33, 6],⟨areaIndex (2,7,9),true,(102083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[268, 3, 317, 22, 342, 36, 331],⟨areaIndex (0,4,7),true,(62607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[211, 297, 39, 310, 35, 274, 270],⟨areaIndex (0,8,9),false,(563851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[3, 15, 23, 308, 310, 299, 31],⟨areaIndex (3,7,9),true,(132399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[261, 293, 28, 299, 13, 22],⟨areaIndex (0,5,8),true,(19157/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[260, 294, 8, 297, 311, 24],⟨areaIndex (2,5,8),true,(148393/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[331, 18],⟨areaIndex (0,2,4),true,(706851/1000000)⟩⟩, .regular ⟨.polynomial 45,[340, 8, 311],⟨areaIndex (0,2,5),true,(322673/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[341, 332, 12],⟨areaIndex (0,2,9),true,(330979/1000000)⟩⟩, .regular ⟨.polynomial 65,[23, 4, 304],⟨areaIndex (0,3,5),true,(2579/8000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(2579/8000)⟩, ⟨areaIndex (0,2,9),true,(330979/1000000)⟩, ⟨areaIndex (0,2,5),true,(322673/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(706851/1000000)⟩, ⟨areaIndex (2,5,8),true,(148393/1000000)⟩, ⟨areaIndex (0,5,8),true,(19157/200000)⟩,
   ⟨areaIndex (3,7,9),true,(132399/1000000)⟩, ⟨areaIndex (0,8,9),false,(563851/1000000)⟩, ⟨areaIndex (0,4,7),true,(62607/250000)⟩,
   ⟨areaIndex (2,7,9),true,(102083/1000000)⟩, ⟨areaIndex (2,4,6),false,(531989/1000000)⟩, ⟨areaIndex (0,5,6),true,(136673/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 67,[12, 30, 304],⟨areaIndex (2,3,6),true,(305107/1000000)⟩⟩, .regular ⟨.polynomial 2,[316, 313, 14],⟨areaIndex (2,4,8),true,(171481/500000)⟩⟩,
   .regular ⟨.polynomial 69,[314, 11, 296],⟨areaIndex (2,8,9),true,(288083/1000000)⟩⟩, .regular ⟨.polynomial 47,[307, 9, 299],⟨areaIndex (3,6,9),true,(318399/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 338, 347, 22, 288],⟨areaIndex (0,5,6),true,(5467/40000)⟩⟩, .regular ⟨.polynomial 49,[8, 322, 6, 325, 293],⟨areaIndex (2,4,9),true,(24957/200000)⟩⟩,
   .regular ⟨.polynomial 76,[6, 305, 34, 311, 273],⟨areaIndex (0,5,8),true,(23947/250000)⟩⟩, .regular ⟨.polynomial 12,[332, 306, 32, 312, 281],⟨areaIndex (3,7,8),true,(21747/125000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 302, 341, 5, 15],⟨areaIndex (2,7,9),true,(51053/500000)⟩⟩, .regular ⟨.polynomial 55,[8, 342, 313, 10, 21, 343, 291],⟨areaIndex (2,6,7),true,(96497/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[309, 11, 322, 28, 14, 343, 17],⟨areaIndex (2,5,7),true,(37457/250000)⟩⟩, .regular ⟨.polynomial 19,[309, 363, 344, 339, 29, 337, 286],⟨areaIndex (0,5,7),true,(48607/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(48607/200000)⟩, ⟨areaIndex (2,5,7),true,(37457/250000)⟩, ⟨areaIndex (2,6,7),true,(96497/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(51053/500000)⟩, ⟨areaIndex (3,7,8),true,(21747/125000)⟩, ⟨areaIndex (0,5,8),true,(23947/250000)⟩,
   ⟨areaIndex (2,4,9),true,(24957/200000)⟩, ⟨areaIndex (0,5,6),true,(5467/40000)⟩, ⟨areaIndex (3,6,9),true,(318399/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(288083/1000000)⟩, ⟨areaIndex (2,4,8),true,(171481/500000)⟩, ⟨areaIndex (2,3,6),true,(305107/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 20,[306, 364, 29, 338, 345, 337, 287],⟨areaIndex (0,7,8),true,(183969/1000000)⟩⟩, .regular ⟨.polynomial 22,[309, 341, 311, 340, 28, 339, 288],⟨areaIndex (5,6,7),true,(183379/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[354, 18, 321, 16, 352, 333, 283],⟨areaIndex (0,3,8),true,(66799/500000)⟩⟩, .regular ⟨.polynomial 25,[367, 314, 341, 8, 363, 320, 289],⟨areaIndex (0,3,7),true,(111021/500000)⟩⟩,
   .regular ⟨.polynomial 60,[336, 2, 325, 6, 332, 320, 235],⟨areaIndex (4,6,7),true,(21401/200000)⟩⟩, .regular ⟨.polynomial 28,[360, 12, 331],⟨areaIndex (0,2,5),true,(12907/40000)⟩⟩,
   .regular ⟨.polynomial 61,[361, 353, 8],⟨areaIndex (0,2,7),true,(282497/1000000)⟩⟩, .regular ⟨.polynomial 62,[4, 12, 324],⟨areaIndex (0,3,5),true,(161193/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 353, 318],⟨areaIndex (0,5,9),true,(85807/200000)⟩⟩, .regular ⟨.polynomial 32,[8, 354, 315],⟨areaIndex (0,8,9),true,(369969/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[346, 343, 8],⟨areaIndex (1,5,7),true,(369379/1000000)⟩⟩, .regular ⟨.polynomial 63,[335, 14, 317],⟨areaIndex (2,8,9),true,(144053/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(144053/500000)⟩, ⟨areaIndex (1,5,7),true,(369379/1000000)⟩, ⟨areaIndex (0,8,9),true,(369969/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(85807/200000)⟩, ⟨areaIndex (0,3,5),true,(161193/500000)⟩, ⟨areaIndex (0,2,7),true,(282497/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(12907/40000)⟩, ⟨areaIndex (4,6,7),true,(21401/200000)⟩, ⟨areaIndex (0,3,7),true,(111021/500000)⟩,
   ⟨areaIndex (0,3,8),true,(66799/500000)⟩, ⟨areaIndex (5,6,7),true,(183379/1000000)⟩, ⟨areaIndex (0,7,8),true,(183969/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[10, 322, 320],⟨areaIndex (5,6,9),true,(369379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[237, 346, 360, 374, 26, 355, 16],⟨areaIndex (2,6,9),true,(72503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[314, 38, 10, 7, 364, 24, 333],⟨areaIndex (4,7,8),true,(156997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[314, 342, 35, 8, 372, 347],⟨areaIndex (2,3,7),true,(57823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[312, 2, 362, 371, 10, 7],⟨areaIndex (0,5,6),true,(136677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[313, 3, 363, 372, 316, 23],⟨areaIndex (2,4,6),false,(265993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, false⟩,[37, 324, 363, 17, 31, 6],⟨areaIndex (2,7,9),true,(10211/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[250, 336, 35, 349, 32, 313, 309],⟨areaIndex (0,8,9),false,(281921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[2, 15, 22, 347, 349, 338, 28],⟨areaIndex (3,7,9),true,(132403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[300, 332, 25, 338, 13, 21],⟨areaIndex (0,5,8),true,(5987/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[301, 333, 26, 339, 362, 11],⟨areaIndex (1,5,8),true,(47503/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[300, 334, 8, 337, 351, 24],⟨areaIndex (2,5,8),true,(371/2500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(371/2500)⟩, ⟨areaIndex (1,5,8),true,(47503/250000)⟩, ⟨areaIndex (0,5,8),true,(5987/62500)⟩,
   ⟨areaIndex (3,7,9),true,(132403/1000000)⟩, ⟨areaIndex (0,8,9),false,(281921/500000)⟩, ⟨areaIndex (2,7,9),true,(10211/100000)⟩,
   ⟨areaIndex (2,4,6),false,(265993/500000)⟩, ⟨areaIndex (0,5,6),true,(136677/1000000)⟩, ⟨areaIndex (2,3,7),true,(57823/500000)⟩,
   ⟨areaIndex (4,7,8),true,(156997/1000000)⟩, ⟨areaIndex (2,6,9),true,(72503/500000)⟩, ⟨areaIndex (5,6,9),true,(369379/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 44,[371, 19],⟨areaIndex (0,2,4),true,(141371/200000)⟩⟩, .regular ⟨.polynomial 45,[380, 8, 351],⟨areaIndex (0,2,5),true,(322677/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[381, 372, 12],⟨areaIndex (0,2,9),true,(165503/500000)⟩⟩, .regular ⟨.polynomial 65,[24, 5, 344],⟨areaIndex (0,3,5),true,(32239/100000)⟩⟩,
   .regular ⟨.polynomial 67,[12, 30, 344],⟨areaIndex (2,3,6),true,(305143/1000000)⟩⟩, .regular ⟨.polynomial 69,[353, 10, 335],⟨areaIndex (2,8,9),true,(28811/100000)⟩⟩,
   .regular ⟨.polynomial 47,[346, 9, 338],⟨areaIndex (3,6,9),true,(318403/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 360, 4, 363, 331],⟨areaIndex (2,4,9),true,(124789/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[4, 343, 32, 349, 311],⟨areaIndex (0,5,8),true,(95793/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 339, 378, 3, 13],⟨areaIndex (2,7,9),true,(25529/250000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 379, 350, 7, 18, 380, 328],⟨areaIndex (2,6,7),true,(19301/200000)⟩⟩, .regular ⟨.polynomial 19,[345, 399, 380, 375, 26, 373, 322],⟨areaIndex (0,5,7),true,(60759/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(60759/250000)⟩, ⟨areaIndex (2,6,7),true,(19301/200000)⟩, ⟨areaIndex (2,7,9),true,(25529/250000)⟩,
   ⟨areaIndex (0,5,8),true,(95793/1000000)⟩, ⟨areaIndex (2,4,9),true,(124789/1000000)⟩, ⟨areaIndex (3,6,9),true,(318403/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(28811/100000)⟩, ⟨areaIndex (2,3,6),true,(305143/1000000)⟩, ⟨areaIndex (0,3,5),true,(32239/100000)⟩,
   ⟨areaIndex (0,2,9),true,(165503/500000)⟩, ⟨areaIndex (0,2,5),true,(322677/1000000)⟩, ⟨areaIndex (0,2,4),true,(141371/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 20,[342, 400, 26, 374, 381, 373, 323],⟨areaIndex (0,7,8),true,(18397/100000)⟩⟩, .regular ⟨.polynomial 22,[345, 377, 347, 376, 24, 375, 324],⟨areaIndex (5,6,7),true,(9169/50000)⟩⟩,
   .regular ⟨.polynomial 25,[402, 349, 376, 5, 398, 355, 324],⟨areaIndex (0,3,7),true,(222043/1000000)⟩⟩, .regular ⟨.polynomial 60,[371, 1, 360, 4, 367, 355, 270],⟨areaIndex (4,6,7),true,(53503/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 385, 350],⟨areaIndex (0,5,9),true,(107259/250000)⟩⟩, .regular ⟨.polynomial 63,[365, 7, 347],⟨areaIndex (2,8,9),true,(72029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[266, 375, 389, 403, 15, 384, 8],⟨areaIndex (2,6,9),true,(72507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 6,0,5, true⟩,[339, 0, 389, 398, 17, 2],⟨areaIndex (0,5,6),true,(68339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 6,2,4, true⟩,[340, 1, 390, 399, 343, 12],⟨areaIndex (2,4,6),false,(106397/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, false⟩,[25, 351, 390, 8, 18, 3],⟨areaIndex (2,7,9),true,(102117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[277, 363, 22, 376, 19, 340, 336],⟨areaIndex (0,8,9),false,(563839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[2, 7, 12, 374, 376, 365, 16],⟨areaIndex (3,7,9),true,(33101/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(33101/250000)⟩, ⟨areaIndex (0,8,9),false,(563839/1000000)⟩, ⟨areaIndex (2,7,9),true,(102117/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(106397/200000)⟩, ⟨areaIndex (0,5,6),true,(68339/500000)⟩, ⟨areaIndex (2,6,9),true,(72507/500000)⟩,
   ⟨areaIndex (2,8,9),true,(72029/250000)⟩, ⟨areaIndex (0,5,9),true,(107259/250000)⟩, ⟨areaIndex (4,6,7),true,(53503/500000)⟩,
   ⟨areaIndex (0,3,7),true,(222043/1000000)⟩, ⟨areaIndex (5,6,7),true,(9169/50000)⟩, ⟨areaIndex (0,7,8),true,(18397/100000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 0,[403, 394, 5],⟨areaIndex (0,2,9),true,(165507/500000)⟩⟩, .regular ⟨.polynomial 77,[10, 394, 1],⟨areaIndex (0,3,9),true,(447447/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[374, 4, 356],⟨areaIndex (2,8,9),true,(288117/1000000)⟩⟩, .regular ⟨.polynomial 47,[367, 3, 359],⟨areaIndex (3,6,9),true,(79601/250000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 358, 397, 1, 5],⟨areaIndex (2,7,9),true,(102119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[277, 386, 400, 414, 4, 395, 0],⟨areaIndex (2,6,9),true,(18127/125000)⟩⟩,
   .regular ⟨.polynomial 0,[409, 400, 0],⟨areaIndex (0,2,9),true,(41377/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(41377/125000)⟩, ⟨areaIndex (2,6,9),true,(18127/125000)⟩, ⟨areaIndex (2,7,9),true,(102119/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(79601/250000)⟩, ⟨areaIndex (2,8,9),true,(288117/1000000)⟩, ⟨areaIndex (0,3,9),true,(447447/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(165507/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(41377/125000)⟩,
   ⟨areaIndex (0,3,9),true,(447447/1000000)⟩, ⟨areaIndex (0,5,6),true,(68339/500000)⟩, ⟨areaIndex (0,5,9),true,(107259/250000)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(47503/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(79601/250000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmhlpStage1
