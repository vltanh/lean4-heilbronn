module

public import Heilbronn.Ten.SixBoundary.ExactHull.Setting
public import Heilbronn.Ten.SixBoundary.ExactHull.Root01
public import Heilbronn.Ten.SixBoundary.ExactHull.Root02
public import Heilbronn.Ten.SixBoundary.ExactHull.Root03
public import Heilbronn.Ten.SixBoundary.ExactHull.Root04
public import Heilbronn.Ten.SixBoundary.ExactHull.Root05
public import Heilbronn.Ten.SixBoundary.ExactHull.Root06
public import Heilbronn.Ten.SixBoundary.ExactHull.Root07
public import Heilbronn.Ten.SixBoundary.ExactHull.Root08

/-! Exhaustive replay of the lower-line roots, upper words and cross words. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cover SignTrace
open TwoLowerSide (vertices no_alternation)
open TwoLowerCaps (topReplay_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

section

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => vertices a h b c e f X

theorem rootsIIcentral (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .II)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (sa : OrientHolds true (Bracket.eval W (0,6,7)))
    (sb : OrientHolds true (Bracket.eval W (2,6,7)))
    (sh : OrientHolds false (Bracket.eval W (1,6,7)))
    (hRS : OrientHolds false (Bracket.eval W (1,8,9))) : False := by
  have hs := startingSigns_hold (mixed := false) p hP hQ
  rcases lt_or_gt_of_ne (p.noncollinear 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCPQ | sCPQ
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeN0000 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ hRS
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,3,5)) from Bracket.read_sound hs (by decide +kernel))
          false sh sa sCPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,3,4)) from Bracket.read_sound hs (by decide +kernel))
          false sh sa sCPQ sEPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,3,4)) from Bracket.read_sound hs (by decide +kernel))
          false sh sa sCPQ sEPQ
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeN0293 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ hRS
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          false sh sa sEPQ sFPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeN0374 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact completeN0375 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ

theorem rootsIImixed (p : Placement a h b c e f X)
    (hP : InLowerSupportCell a h b c (X 0) .I)
    (hQ : InLowerSupportCell a h b c (X 1) .II)
    (hRS : OrientHolds false (Bracket.eval W (1,8,9))) : False := by
  obtain ⟨sh,sb⟩ := p.lower.mixed_line_ends hP hQ
  have sa := p.lower.mixed_left_negative hP hQ
  have hs := startingSigns_hold (mixed := true) p hP hQ
  rcases lt_or_gt_of_ne (p.noncollinear 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sCPQ | sCPQ
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact completeN0376 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ
      · exact completeN0377 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ hRS
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,4,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,4,5)) from Bracket.read_sound hs (by decide +kernel))
          true sh sa sEPQ sFPQ
      · exact completeN0410 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ hRS
  · rcases lt_or_gt_of_ne (p.noncollinear 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sEPQ | sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,3,4)) from Bracket.read_sound hs (by decide +kernel))
          true sh sa sCPQ sEPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,4)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,3,4)) from Bracket.read_sound hs (by decide +kernel))
          true sh sa sCPQ sEPQ
    · rcases lt_or_gt_of_ne (p.noncollinear 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) with sFPQ | sFPQ
      · exact no_alternation
          (show OrientHolds true (Bracket.eval W (1,0,3)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,0,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (1,3,5)) from Bracket.read_sound hs (by decide +kernel)) (show OrientHolds true (Bracket.eval W (0,3,5)) from Bracket.read_sound hs (by decide +kernel))
          true sh sa sCPQ sFPQ
      · exact completeN0543 p hP hQ hs sa sb sCPQ sh sEPQ sFPQ hRS

end

end Heilbronn.Ten.SixBoundary.ExactHull
