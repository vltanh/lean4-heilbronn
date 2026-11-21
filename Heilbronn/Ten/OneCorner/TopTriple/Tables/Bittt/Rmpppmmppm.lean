module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmppmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-91994687061) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-4974619097) 28343750000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (1, 5, 7) true ((mkRat (75130311921) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-564987439) 250000000000)),
    .box (1, 5, 9) true ((mkRat (4757978179) 100000000000)),
    .box (1, 6, 8) true ((mkRat (9195462691) 250000000000)),
    .box (2, 5, 7) false ((mkRat (558832499) 25000000000)),
    .box (3, 5, 8) false ((mkRat (11310338439) 250000000000)),
    .box (4, 5, 7) true ((mkRat (18587118921) 1000000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (266229447) 1000000000)),
    .capacity ⟨(1, 4, 9), [], 6, ((1, 6, 9), true)⟩ false ((mkRat (119332887) 500000000)),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true)],
   .cluster 0 7 4 9 5 6⟩

def bittt_node_rmpppmmppmEndInput : Box := [((mkRat (347) 500), 1), ((mkRat (481661) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2823) 12500), (mkRat (298643) 500000)), ((mkRat (30973) 100000), (mkRat (624157) 1000000)), ((mkRat (385987) 1000000), (mkRat (907) 1000)), ((mkRat (2014) 15625), (mkRat (261513) 500000)), ((mkRat (738809) 1000000), 1), ((mkRat (240911) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788811) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmppmEndFacts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmpppmmppmEndSignData1 : List SignStep := (bittt_node_rmpppmmppmEnd.signs.drop 0).take 8
def bittt_node_rmpppmmppmEndFacts1 : List SFact := bittt_node_rmpppmmppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppmEndFacts0
theorem bittt_node_rmpppmmppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmppmEndInput bittt_node_rmpppmmppmEndFacts0 bittt_node_rmpppmmppmEndSignData1 = some bittt_node_rmpppmmppmEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmppmEndSignData2 : List SignStep := (bittt_node_rmpppmmppmEnd.signs.drop 8).take 8
def bittt_node_rmpppmmppmEndFacts2 : List SFact := bittt_node_rmpppmmppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppmEndFacts1
theorem bittt_node_rmpppmmppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmppmEndInput bittt_node_rmpppmmppmEndFacts1 bittt_node_rmpppmmppmEndSignData2 = some bittt_node_rmpppmmppmEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmppmEndSignData3 : List SignStep := (bittt_node_rmpppmmppmEnd.signs.drop 16).take 8
def bittt_node_rmpppmmppmEndFacts3 : List SFact := bittt_node_rmpppmmppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppmEndFacts2
theorem bittt_node_rmpppmmppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmppmEndInput bittt_node_rmpppmmppmEndFacts2 bittt_node_rmpppmmppmEndSignData3 = some bittt_node_rmpppmmppmEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmppmEndSignData4 : List SignStep := (bittt_node_rmpppmmppmEnd.signs.drop 24).take 8
def bittt_node_rmpppmmppmEndFacts4 : List SFact := bittt_node_rmpppmmppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppmEndFacts3
theorem bittt_node_rmpppmmppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmppmEndInput bittt_node_rmpppmmppmEndFacts3 bittt_node_rmpppmmppmEndSignData4 = some bittt_node_rmpppmmppmEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmppmEndSignData5 : List SignStep := (bittt_node_rmpppmmppmEnd.signs.drop 32).take 8
def bittt_node_rmpppmmppmEndFacts5 : List SFact := bittt_node_rmpppmmppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppmEndFacts4
theorem bittt_node_rmpppmmppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmppmEndInput bittt_node_rmpppmmppmEndFacts4 bittt_node_rmpppmmppmEndSignData5 = some bittt_node_rmpppmmppmEndFacts5 := by
  decide +kernel

def bittt_node_rmpppmmppmEndSignData6 : List SignStep := (bittt_node_rmpppmmppmEnd.signs.drop 40).take 1
def bittt_node_rmpppmmppmEndFacts6 : List SFact := bittt_node_rmpppmmppmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmppmEndFacts5
theorem bittt_node_rmpppmmppmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppmmppmEndInput bittt_node_rmpppmmppmEndFacts5 bittt_node_rmpppmmppmEndSignData6 = some bittt_node_rmpppmmppmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppmmppmEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmppmEndInput bittt_node_rmpppmmppmEndFacts0 bittt_node_rmpppmmppmEnd.signs = some bittt_node_rmpppmmppmEndFacts6 := by
  let chunks := bittt_node_rmpppmmppmEndSignData1 ++ (bittt_node_rmpppmmppmEndSignData2 ++ (bittt_node_rmpppmmppmEndSignData3 ++ (bittt_node_rmpppmmppmEndSignData4 ++ (bittt_node_rmpppmmppmEndSignData5 ++ (bittt_node_rmpppmmppmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmppmEndInput bittt_node_rmpppmmppmEndFacts0 steps = some bittt_node_rmpppmmppmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmppmEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmppmEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmppmEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmppmEndSigns4_checked (replaySigns_compose bittt_node_rmpppmmppmEndSigns5_checked (bittt_node_rmpppmmppmEndSigns6_checked))))))

theorem bittt_node_rmpppmmppmEnd_checked : bittt_node_rmpppmmppmEnd.check .bittt bittt_node_rmpppmmppmEndInput (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmpppmmppmEndSigns_checked
  decide +kernel

def bittt_node_rmpppmmppm : Branch :=
  .geometry bittt_node_rmpppmmppmEnd

theorem bittt_node_rmpppmmppm_checked : bittt_node_rmpppmmppm.check .bittt [((mkRat (347) 500), 1), ((mkRat (481661) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2823) 12500), (mkRat (298643) 500000)), ((mkRat (30973) 100000), (mkRat (624157) 1000000)), ((mkRat (385987) 1000000), (mkRat (907) 1000)), ((mkRat (2014) 15625), (mkRat (261513) 500000)), ((mkRat (738809) 1000000), 1), ((mkRat (240911) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788811) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))] (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  change bittt_node_rmpppmmppmEnd.check .bittt bittt_node_rmpppmmppmEndInput (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true
  rw [bittt_node_rmpppmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
