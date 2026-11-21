module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmppmpppmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmppmpppmmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-72365999987) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-113773915437) 250000000000)),
    .box (0, 4, 5) false ((mkRat (-35945530291) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-651977849) 2500000000)),
    .box (0, 4, 9) false ((mkRat (-3114279209) 20000000000)),
    .box (0, 5, 8) true ((mkRat (9071134621) 500000000000)),
    .box (0, 5, 9) true ((mkRat (-17718286427) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (-50612853403) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-34792709703) 250000000000)),
    .box (1, 3, 5) false ((mkRat (-1710550837) 40000000000)),
    .box (1, 3, 9) true ((mkRat (16892932293) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (31704107157) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-223594520401) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-190094575157) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-33677878389) 250000000000)),
    .box (1, 6, 8) true ((mkRat (3405773539) 62500000000)),
    .box (1, 6, 9) true ((mkRat (41229392207) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (11436086649) 200000000000)),
    .box (2, 5, 6) false ((mkRat (9970216887) 125000000000)),
    .box (2, 5, 7) false ((mkRat (43617148001) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (13995132657) 200000000000)),
    .box (2, 7, 9) true ((mkRat (-113309270451) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-306723918169) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-36148841407) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-51768914739) 250000000000)),
    .box (3, 6, 8) false ((mkRat (30134745419) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-191688563817) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-1126335129) 125000000000)),
    .box (4, 6, 7) true ((mkRat (-2615869) 1953125000)),
    .box (4, 6, 9) true ((mkRat (4354240131) 50000000000)),
    .box (5, 7, 9) true ((mkRat (-39577808523) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (25444226301) 1000000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 8, ((0, 6, 8), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .capacity ⟨(3, 5, 8), [6], 9, ((5, 8, 9), true)⟩ false ((mkRat (138590797363) 200000000000)),
    .plucker ⟨6, 0, 1, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨8, 0, 2, 5, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 5, 6, 9⟩ ((6, 8, 9), true)],
   .mesh (0, 3, 8, 6, 5, 9) false⟩

def bittt_node_rpmppmpppmmEndInput : Box := [((mkRat (274) 625), (mkRat (231471) 250000)), ((mkRat (274) 625), (mkRat (55833) 62500)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (100443) 1000000), (mkRat (42593) 200000)), ((mkRat (224879) 1000000), (mkRat (109857) 200000)), ((mkRat (116407) 1000000), (mkRat (212013) 1000000)), ((mkRat (49651) 125000), (mkRat (703369) 1000000)), ((mkRat (351939) 1000000), (mkRat (8007) 12500)), ((mkRat (902667) 1000000), 1), ((mkRat (8187) 15625), (mkRat (440371) 500000)), ((mkRat (530937) 1000000), (mkRat (44013) 50000)), ((mkRat (374611) 500000), 1), ((mkRat (339901) 1000000), (mkRat (172519) 250000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))]

def bittt_node_rpmppmpppmmEndFacts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmppmpppmmEndSignData1 : List SignStep := (bittt_node_rpmppmpppmmEnd.signs.drop 0).take 8
def bittt_node_rpmppmpppmmEndFacts1 : List SFact := bittt_node_rpmppmpppmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmmEndFacts0
theorem bittt_node_rpmppmpppmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmppmpppmmEndInput bittt_node_rpmppmpppmmEndFacts0 bittt_node_rpmppmpppmmEndSignData1 = some bittt_node_rpmppmpppmmEndFacts1 := by
  decide +kernel

def bittt_node_rpmppmpppmmEndSignData2 : List SignStep := (bittt_node_rpmppmpppmmEnd.signs.drop 8).take 8
def bittt_node_rpmppmpppmmEndFacts2 : List SFact := bittt_node_rpmppmpppmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmmEndFacts1
theorem bittt_node_rpmppmpppmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmppmpppmmEndInput bittt_node_rpmppmpppmmEndFacts1 bittt_node_rpmppmpppmmEndSignData2 = some bittt_node_rpmppmpppmmEndFacts2 := by
  decide +kernel

def bittt_node_rpmppmpppmmEndSignData3 : List SignStep := (bittt_node_rpmppmpppmmEnd.signs.drop 16).take 8
def bittt_node_rpmppmpppmmEndFacts3 : List SFact := bittt_node_rpmppmpppmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmmEndFacts2
theorem bittt_node_rpmppmpppmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmppmpppmmEndInput bittt_node_rpmppmpppmmEndFacts2 bittt_node_rpmppmpppmmEndSignData3 = some bittt_node_rpmppmpppmmEndFacts3 := by
  decide +kernel

def bittt_node_rpmppmpppmmEndSignData4 : List SignStep := (bittt_node_rpmppmpppmmEnd.signs.drop 24).take 8
def bittt_node_rpmppmpppmmEndFacts4 : List SFact := bittt_node_rpmppmpppmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmmEndFacts3
theorem bittt_node_rpmppmpppmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmppmpppmmEndInput bittt_node_rpmppmpppmmEndFacts3 bittt_node_rpmppmpppmmEndSignData4 = some bittt_node_rpmppmpppmmEndFacts4 := by
  decide +kernel

def bittt_node_rpmppmpppmmEndSignData5 : List SignStep := (bittt_node_rpmppmpppmmEnd.signs.drop 32).take 8
def bittt_node_rpmppmpppmmEndFacts5 : List SFact := bittt_node_rpmppmpppmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmmEndFacts4
theorem bittt_node_rpmppmpppmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmppmpppmmEndInput bittt_node_rpmppmpppmmEndFacts4 bittt_node_rpmppmpppmmEndSignData5 = some bittt_node_rpmppmpppmmEndFacts5 := by
  decide +kernel

def bittt_node_rpmppmpppmmEndSignData6 : List SignStep := (bittt_node_rpmppmpppmmEnd.signs.drop 40).take 2
def bittt_node_rpmppmpppmmEndFacts6 : List SFact := bittt_node_rpmppmpppmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmmEndFacts5
theorem bittt_node_rpmppmpppmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmppmpppmmEndInput bittt_node_rpmppmpppmmEndFacts5 bittt_node_rpmppmpppmmEndSignData6 = some bittt_node_rpmppmpppmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmppmpppmmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmppmpppmmEndInput bittt_node_rpmppmpppmmEndFacts0 bittt_node_rpmppmpppmmEnd.signs = some bittt_node_rpmppmpppmmEndFacts6 := by
  let chunks := bittt_node_rpmppmpppmmEndSignData1 ++ (bittt_node_rpmppmpppmmEndSignData2 ++ (bittt_node_rpmppmpppmmEndSignData3 ++ (bittt_node_rpmppmpppmmEndSignData4 ++ (bittt_node_rpmppmpppmmEndSignData5 ++ (bittt_node_rpmppmpppmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmppmpppmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpppmmEndInput bittt_node_rpmppmpppmmEndFacts0 steps = some bittt_node_rpmppmpppmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmppmpppmmEndSigns1_checked (replaySigns_compose bittt_node_rpmppmpppmmEndSigns2_checked (replaySigns_compose bittt_node_rpmppmpppmmEndSigns3_checked (replaySigns_compose bittt_node_rpmppmpppmmEndSigns4_checked (replaySigns_compose bittt_node_rpmppmpppmmEndSigns5_checked (bittt_node_rpmppmpppmmEndSigns6_checked))))))

theorem bittt_node_rpmppmpppmmEnd_checked : bittt_node_rpmppmpppmmEnd.check .bittt bittt_node_rpmppmpppmmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmppmpppmmEndSigns_checked
  decide +kernel

def bittt_node_rpmppmpppmm : Branch :=
  .geometry bittt_node_rpmppmpppmmEnd

theorem bittt_node_rpmppmpppmm_checked : bittt_node_rpmppmpppmm.check .bittt [((mkRat (274) 625), (mkRat (231471) 250000)), ((mkRat (274) 625), (mkRat (55833) 62500)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (100443) 1000000), (mkRat (42593) 200000)), ((mkRat (224879) 1000000), (mkRat (109857) 200000)), ((mkRat (116407) 1000000), (mkRat (212013) 1000000)), ((mkRat (49651) 125000), (mkRat (703369) 1000000)), ((mkRat (351939) 1000000), (mkRat (8007) 12500)), ((mkRat (902667) 1000000), 1), ((mkRat (8187) 15625), (mkRat (440371) 500000)), ((mkRat (530937) 1000000), (mkRat (44013) 50000)), ((mkRat (374611) 500000), 1), ((mkRat (339901) 1000000), (mkRat (172519) 250000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))] (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  change bittt_node_rpmppmpppmmEnd.check .bittt bittt_node_rpmppmpppmmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true
  rw [bittt_node_rpmppmpppmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
