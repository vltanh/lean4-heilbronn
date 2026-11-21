module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmmpmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-27939484191) 226750000000)),
    .box (0, 3, 9) true ((mkRat (-2685384747) 22675000000)),
    .box (0, 4, 6) false ((mkRat (-29166892667) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-1388115507) 500000000000)),
    .box (1, 5, 8) true ((mkRat (20586957047) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-4659973621) 500000000000)),
    .box (4, 5, 7) true ((mkRat (1618880051) 100000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 1, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (67278540867) 100000000000)),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨6, 0, 1, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 0, 5, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((5, 8, 9), false)],
   .cluster 0 4 7 9 5 6⟩

def bittt_node_rmmppppmmmmmpmEndInput : Box := [((mkRat (347) 500), 1), ((mkRat (325003) 1000000), (mkRat (918711) 1000000)), ((mkRat (25307) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (61963) 500000), (mkRat (520191) 1000000)), ((mkRat (332553) 1000000), (mkRat (14121) 20000)), ((mkRat (160089) 500000), (mkRat (849663) 1000000)), ((mkRat (247079) 1000000), (mkRat (659627) 1000000)), ((mkRat (172637) 200000), 1), ((mkRat (21607) 50000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (153433) 250000), 1), ((mkRat (352761) 1000000), (mkRat (42411) 50000)), ((mkRat (459771) 1000000), (mkRat (881667) 1000000))]

def bittt_node_rmmppppmmmmmpmEndFacts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmmppppmmmmmpmEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmmpmEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmmpmEndFacts1 : List SFact := bittt_node_rmmppppmmmmmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpmEndFacts0
theorem bittt_node_rmmppppmmmmmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpmEndInput bittt_node_rmmppppmmmmmpmEndFacts0 bittt_node_rmmppppmmmmmpmEndSignData1 = some bittt_node_rmmppppmmmmmpmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpmEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmmpmEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmmpmEndFacts2 : List SFact := bittt_node_rmmppppmmmmmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpmEndFacts1
theorem bittt_node_rmmppppmmmmmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpmEndInput bittt_node_rmmppppmmmmmpmEndFacts1 bittt_node_rmmppppmmmmmpmEndSignData2 = some bittt_node_rmmppppmmmmmpmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpmEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmmpmEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmmpmEndFacts3 : List SFact := bittt_node_rmmppppmmmmmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpmEndFacts2
theorem bittt_node_rmmppppmmmmmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpmEndInput bittt_node_rmmppppmmmmmpmEndFacts2 bittt_node_rmmppppmmmmmpmEndSignData3 = some bittt_node_rmmppppmmmmmpmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpmEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmmpmEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmmpmEndFacts4 : List SFact := bittt_node_rmmppppmmmmmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpmEndFacts3
theorem bittt_node_rmmppppmmmmmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpmEndInput bittt_node_rmmppppmmmmmpmEndFacts3 bittt_node_rmmppppmmmmmpmEndSignData4 = some bittt_node_rmmppppmmmmmpmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpmEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmmpmEnd.signs.drop 32).take 8
def bittt_node_rmmppppmmmmmpmEndFacts5 : List SFact := bittt_node_rmmppppmmmmmpmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpmEndFacts4
theorem bittt_node_rmmppppmmmmmpmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpmEndInput bittt_node_rmmppppmmmmmpmEndFacts4 bittt_node_rmmppppmmmmmpmEndSignData5 = some bittt_node_rmmppppmmmmmpmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpmEndInput bittt_node_rmmppppmmmmmpmEndFacts0 bittt_node_rmmppppmmmmmpmEnd.signs = some bittt_node_rmmppppmmmmmpmEndFacts5 := by
  let chunks := bittt_node_rmmppppmmmmmpmEndSignData1 ++ (bittt_node_rmmppppmmmmmpmEndSignData2 ++ (bittt_node_rmmppppmmmmmpmEndSignData3 ++ (bittt_node_rmmppppmmmmmpmEndSignData4 ++ (bittt_node_rmmppppmmmmmpmEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmmpmEndInput bittt_node_rmmppppmmmmmpmEndFacts0 steps = some bittt_node_rmmppppmmmmmpmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmmpmEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmmpmEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmmpmEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmmpmEndSigns4_checked (bittt_node_rmmppppmmmmmpmEndSigns5_checked)))))

theorem bittt_node_rmmppppmmmmmpmEnd_checked : bittt_node_rmmppppmmmmmpmEnd.check .bittt bittt_node_rmmppppmmmmmpmEndInput (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmmppppmmmmmpmEndSigns_checked
  decide +kernel

def bittt_node_rmmppppmmmmmpm : Branch :=
  .geometry bittt_node_rmmppppmmmmmpmEnd

theorem bittt_node_rmmppppmmmmmpm_checked : bittt_node_rmmppppmmmmmpm.check .bittt [((mkRat (347) 500), 1), ((mkRat (325003) 1000000), (mkRat (918711) 1000000)), ((mkRat (25307) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (61963) 500000), (mkRat (520191) 1000000)), ((mkRat (332553) 1000000), (mkRat (14121) 20000)), ((mkRat (160089) 500000), (mkRat (849663) 1000000)), ((mkRat (247079) 1000000), (mkRat (659627) 1000000)), ((mkRat (172637) 200000), 1), ((mkRat (21607) 50000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (153433) 250000), 1), ((mkRat (352761) 1000000), (mkRat (42411) 50000)), ((mkRat (459771) 1000000), (mkRat (881667) 1000000))] (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rmmppppmmmmmpmEnd.check .bittt bittt_node_rmmppppmmmmmpmEndInput (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true
  rw [bittt_node_rmmppppmmmmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
