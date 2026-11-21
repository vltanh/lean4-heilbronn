module

public import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Setting
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmpmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmpmpm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmpmppm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rmpmpppm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmpmpppp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rmppmmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rmppmmp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmppmp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmpppmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rmpppmpmmmmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rmpppmpmmmmp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rmpppmpmmmp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rmpppmpmmp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rmpppmpmp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmpppmpp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmppppm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rmpppppm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rmpppppp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rpm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmmpm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmmppm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmmpppmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmmpppmp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmmppppmmmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmmppppmmmp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmmppppmmpm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmmppppmmpp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmmppppmp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmmppppp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmpmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmpmpmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmpmpmpm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmpmpmpp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmpmppm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmpmpppm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmpmpppp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmppmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmppmpm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmppmppmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmppmppmpmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmppmppmpmp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmppmppmpp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmppmppp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmpppm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rppmppppm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmpppppmmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmpppppmmp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmpppppmpm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmpppppmpp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rppmpppppp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rpppmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rpppmpmmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rpppmpmmpmm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rpppmpmmpmp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rpppmpmmpp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rpppmpmp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rpppmppm
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Areas.Rpppmppp
import Heilbronn.Ten.SixBoundary.LowerUpperSidePair.Rows.Rpppp

/-! The full binary determinant tree of the lower-upper side-pair proof. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperSidePair

open Cover SignTrace

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem Setting.excluded {a h b c e f : ℝ} {X : Fin 4 → Point}
    (p : Setting a h b c e f X) : False := by
  rcases lt_or_gt_of_ne (p.area_ne 7 8 9 (by decide) (by decide) (by decide)) with hr | hr
  · rcases lt_or_gt_of_ne (p.area_ne 6 8 9 (by decide) (by decide) (by decide)) with hrm | hrm
    · apply rmm.excluded p
      simp only [AllHold,rmm.assumptions,List.forall_mem_cons]
      exact ⟨Bracket.fact_intro (7,8,9) false hr,
        Bracket.fact_intro (6,8,9) false hrm,
        List.forall_mem_nil _⟩
    · rcases lt_or_gt_of_ne (p.area_ne 5 6 7 (by decide) (by decide) (by decide)) with hrmp | hrmp
      · rcases lt_or_gt_of_ne (p.area_ne 0 6 7 (by decide) (by decide) (by decide)) with hrmpm | hrmpm
        · apply rmpmm.excluded p
          simp only [AllHold,rmpmm.assumptions,List.forall_mem_cons]
          exact ⟨Bracket.fact_intro (7,8,9) false hr,
            Bracket.fact_intro (6,8,9) true hrm,
            Bracket.fact_intro (5,6,7) false hrmp,
            Bracket.fact_intro (0,6,7) false hrmpm,
            List.forall_mem_nil _⟩
        · rcases lt_or_gt_of_ne (p.area_ne 2 6 7 (by decide) (by decide) (by decide)) with hrmpmp | hrmpmp
          · apply rmpmpm.excluded p
            simp only [AllHold,rmpmpm.assumptions,List.forall_mem_cons]
            exact ⟨Bracket.fact_intro (7,8,9) false hr,
              Bracket.fact_intro (6,8,9) true hrm,
              Bracket.fact_intro (5,6,7) false hrmp,
              Bracket.fact_intro (0,6,7) true hrmpm,
              Bracket.fact_intro (2,6,7) false hrmpmp,
              List.forall_mem_nil _⟩
          · rcases lt_or_gt_of_ne (p.area_ne 0 8 9 (by decide) (by decide) (by decide)) with hrmpmpp | hrmpmpp
            · apply rmpmppm.excluded p
              simp only [AllHold,rmpmppm.assumptions,List.forall_mem_cons]
              exact ⟨Bracket.fact_intro (7,8,9) false hr,
                Bracket.fact_intro (6,8,9) true hrm,
                Bracket.fact_intro (5,6,7) false hrmp,
                Bracket.fact_intro (0,6,7) true hrmpm,
                Bracket.fact_intro (2,6,7) true hrmpmp,
                Bracket.fact_intro (0,8,9) false hrmpmpp,
                List.forall_mem_nil _⟩
            · rcases lt_or_gt_of_ne (p.area_ne 1 8 9 (by decide) (by decide) (by decide)) with hrmpmppp | hrmpmppp
              · apply rmpmpppm.excluded p
                simp only [AllHold,rmpmpppm.assumptions,List.forall_mem_cons]
                exact ⟨Bracket.fact_intro (7,8,9) false hr,
                  Bracket.fact_intro (6,8,9) true hrm,
                  Bracket.fact_intro (5,6,7) false hrmp,
                  Bracket.fact_intro (0,6,7) true hrmpm,
                  Bracket.fact_intro (2,6,7) true hrmpmp,
                  Bracket.fact_intro (0,8,9) true hrmpmpp,
                  Bracket.fact_intro (1,8,9) false hrmpmppp,
                  List.forall_mem_nil _⟩
              · apply rmpmpppp.excluded p
                simp only [AllHold,rmpmpppp.assumptions,List.forall_mem_cons]
                exact ⟨Bracket.fact_intro (7,8,9) false hr,
                  Bracket.fact_intro (6,8,9) true hrm,
                  Bracket.fact_intro (5,6,7) false hrmp,
                  Bracket.fact_intro (0,6,7) true hrmpm,
                  Bracket.fact_intro (2,6,7) true hrmpmp,
                  Bracket.fact_intro (0,8,9) true hrmpmpp,
                  Bracket.fact_intro (1,8,9) true hrmpmppp,
                  List.forall_mem_nil _⟩
      · rcases lt_or_gt_of_ne (p.area_ne 0 6 7 (by decide) (by decide) (by decide)) with hrmpp | hrmpp
        · rcases lt_or_gt_of_ne (p.area_ne 5 8 9 (by decide) (by decide) (by decide)) with hrmppm | hrmppm
          · rcases lt_or_gt_of_ne (p.area_ne 1 8 9 (by decide) (by decide) (by decide)) with hrmppmm | hrmppmm
            · apply rmppmmm.excluded p
              simp only [AllHold,rmppmmm.assumptions,List.forall_mem_cons]
              exact ⟨Bracket.fact_intro (7,8,9) false hr,
                Bracket.fact_intro (6,8,9) true hrm,
                Bracket.fact_intro (5,6,7) true hrmp,
                Bracket.fact_intro (0,6,7) false hrmpp,
                Bracket.fact_intro (5,8,9) false hrmppm,
                Bracket.fact_intro (1,8,9) false hrmppmm,
                List.forall_mem_nil _⟩
            · apply rmppmmp.excluded p
              simp only [AllHold,rmppmmp.assumptions,List.forall_mem_cons]
              exact ⟨Bracket.fact_intro (7,8,9) false hr,
                Bracket.fact_intro (6,8,9) true hrm,
                Bracket.fact_intro (5,6,7) true hrmp,
                Bracket.fact_intro (0,6,7) false hrmpp,
                Bracket.fact_intro (5,8,9) false hrmppm,
                Bracket.fact_intro (1,8,9) true hrmppmm,
                List.forall_mem_nil _⟩
          · apply rmppmp.excluded p
            simp only [AllHold,rmppmp.assumptions,List.forall_mem_cons]
            exact ⟨Bracket.fact_intro (7,8,9) false hr,
              Bracket.fact_intro (6,8,9) true hrm,
              Bracket.fact_intro (5,6,7) true hrmp,
              Bracket.fact_intro (0,6,7) false hrmpp,
              Bracket.fact_intro (5,8,9) true hrmppm,
              List.forall_mem_nil _⟩
        · rcases lt_or_gt_of_ne (p.area_ne 2 6 7 (by decide) (by decide) (by decide)) with hrmppp | hrmppp
          · rcases lt_or_gt_of_ne (p.area_ne 0 8 9 (by decide) (by decide) (by decide)) with hrmpppm | hrmpppm
            · apply rmpppmm.excluded p
              simp only [AllHold,rmpppmm.assumptions,List.forall_mem_cons]
              exact ⟨Bracket.fact_intro (7,8,9) false hr,
                Bracket.fact_intro (6,8,9) true hrm,
                Bracket.fact_intro (5,6,7) true hrmp,
                Bracket.fact_intro (0,6,7) true hrmpp,
                Bracket.fact_intro (2,6,7) false hrmppp,
                Bracket.fact_intro (0,8,9) false hrmpppm,
                List.forall_mem_nil _⟩
            · rcases lt_or_gt_of_ne (p.area_ne 5 8 9 (by decide) (by decide) (by decide)) with hrmpppmp | hrmpppmp
              · rcases lt_or_gt_of_ne (p.area_ne 1 8 9 (by decide) (by decide) (by decide)) with hrmpppmpm | hrmpppmpm
                · rcases lt_or_gt_of_ne (p.area_ne 0 4 6 (by decide) (by decide) (by decide)) with hrmpppmpmm | hrmpppmpmm
                  · rcases lt_or_gt_of_ne (p.area_ne 2 5 6 (by decide) (by decide) (by decide)) with hrmpppmpmmm | hrmpppmpmmm
                    · rcases lt_or_gt_of_ne (p.area_ne 0 6 8 (by decide) (by decide) (by decide)) with hrmpppmpmmmm | hrmpppmpmmmm
                      · apply rmpppmpmmmmm.excluded p
                        simp only [AllHold,rmpppmpmmmmm.assumptions,List.forall_mem_cons]
                        exact ⟨Bracket.fact_intro (7,8,9) false hr,
                          Bracket.fact_intro (6,8,9) true hrm,
                          Bracket.fact_intro (5,6,7) true hrmp,
                          Bracket.fact_intro (0,6,7) true hrmpp,
                          Bracket.fact_intro (2,6,7) false hrmppp,
                          Bracket.fact_intro (0,8,9) true hrmpppm,
                          Bracket.fact_intro (5,8,9) false hrmpppmp,
                          Bracket.fact_intro (1,8,9) false hrmpppmpm,
                          Bracket.fact_intro (0,4,6) false hrmpppmpmm,
                          Bracket.fact_intro (2,5,6) false hrmpppmpmmm,
                          Bracket.fact_intro (0,6,8) false hrmpppmpmmmm,
                          List.forall_mem_nil _⟩
                      · apply rmpppmpmmmmp.excluded p
                        simp only [AllHold,rmpppmpmmmmp.assumptions,List.forall_mem_cons]
                        exact ⟨Bracket.fact_intro (7,8,9) false hr,
                          Bracket.fact_intro (6,8,9) true hrm,
                          Bracket.fact_intro (5,6,7) true hrmp,
                          Bracket.fact_intro (0,6,7) true hrmpp,
                          Bracket.fact_intro (2,6,7) false hrmppp,
                          Bracket.fact_intro (0,8,9) true hrmpppm,
                          Bracket.fact_intro (5,8,9) false hrmpppmp,
                          Bracket.fact_intro (1,8,9) false hrmpppmpm,
                          Bracket.fact_intro (0,4,6) false hrmpppmpmm,
                          Bracket.fact_intro (2,5,6) false hrmpppmpmmm,
                          Bracket.fact_intro (0,6,8) true hrmpppmpmmmm,
                          List.forall_mem_nil _⟩
                    · apply rmpppmpmmmp.excluded p
                      simp only [AllHold,rmpppmpmmmp.assumptions,List.forall_mem_cons]
                      exact ⟨Bracket.fact_intro (7,8,9) false hr,
                        Bracket.fact_intro (6,8,9) true hrm,
                        Bracket.fact_intro (5,6,7) true hrmp,
                        Bracket.fact_intro (0,6,7) true hrmpp,
                        Bracket.fact_intro (2,6,7) false hrmppp,
                        Bracket.fact_intro (0,8,9) true hrmpppm,
                        Bracket.fact_intro (5,8,9) false hrmpppmp,
                        Bracket.fact_intro (1,8,9) false hrmpppmpm,
                        Bracket.fact_intro (0,4,6) false hrmpppmpmm,
                        Bracket.fact_intro (2,5,6) true hrmpppmpmmm,
                        List.forall_mem_nil _⟩
                  · apply rmpppmpmmp.excluded p
                    simp only [AllHold,rmpppmpmmp.assumptions,List.forall_mem_cons]
                    exact ⟨Bracket.fact_intro (7,8,9) false hr,
                      Bracket.fact_intro (6,8,9) true hrm,
                      Bracket.fact_intro (5,6,7) true hrmp,
                      Bracket.fact_intro (0,6,7) true hrmpp,
                      Bracket.fact_intro (2,6,7) false hrmppp,
                      Bracket.fact_intro (0,8,9) true hrmpppm,
                      Bracket.fact_intro (5,8,9) false hrmpppmp,
                      Bracket.fact_intro (1,8,9) false hrmpppmpm,
                      Bracket.fact_intro (0,4,6) true hrmpppmpmm,
                      List.forall_mem_nil _⟩
                · apply rmpppmpmp.excluded p
                  simp only [AllHold,rmpppmpmp.assumptions,List.forall_mem_cons]
                  exact ⟨Bracket.fact_intro (7,8,9) false hr,
                    Bracket.fact_intro (6,8,9) true hrm,
                    Bracket.fact_intro (5,6,7) true hrmp,
                    Bracket.fact_intro (0,6,7) true hrmpp,
                    Bracket.fact_intro (2,6,7) false hrmppp,
                    Bracket.fact_intro (0,8,9) true hrmpppm,
                    Bracket.fact_intro (5,8,9) false hrmpppmp,
                    Bracket.fact_intro (1,8,9) true hrmpppmpm,
                    List.forall_mem_nil _⟩
              · apply rmpppmpp.excluded p
                simp only [AllHold,rmpppmpp.assumptions,List.forall_mem_cons]
                exact ⟨Bracket.fact_intro (7,8,9) false hr,
                  Bracket.fact_intro (6,8,9) true hrm,
                  Bracket.fact_intro (5,6,7) true hrmp,
                  Bracket.fact_intro (0,6,7) true hrmpp,
                  Bracket.fact_intro (2,6,7) false hrmppp,
                  Bracket.fact_intro (0,8,9) true hrmpppm,
                  Bracket.fact_intro (5,8,9) true hrmpppmp,
                  List.forall_mem_nil _⟩
          · rcases lt_or_gt_of_ne (p.area_ne 0 8 9 (by decide) (by decide) (by decide)) with hrmpppp | hrmpppp
            · apply rmppppm.excluded p
              simp only [AllHold,rmppppm.assumptions,List.forall_mem_cons]
              exact ⟨Bracket.fact_intro (7,8,9) false hr,
                Bracket.fact_intro (6,8,9) true hrm,
                Bracket.fact_intro (5,6,7) true hrmp,
                Bracket.fact_intro (0,6,7) true hrmpp,
                Bracket.fact_intro (2,6,7) true hrmppp,
                Bracket.fact_intro (0,8,9) false hrmpppp,
                List.forall_mem_nil _⟩
            · rcases lt_or_gt_of_ne (p.area_ne 5 8 9 (by decide) (by decide) (by decide)) with hrmppppp | hrmppppp
              · apply rmpppppm.excluded p
                simp only [AllHold,rmpppppm.assumptions,List.forall_mem_cons]
                exact ⟨Bracket.fact_intro (7,8,9) false hr,
                  Bracket.fact_intro (6,8,9) true hrm,
                  Bracket.fact_intro (5,6,7) true hrmp,
                  Bracket.fact_intro (0,6,7) true hrmpp,
                  Bracket.fact_intro (2,6,7) true hrmppp,
                  Bracket.fact_intro (0,8,9) true hrmpppp,
                  Bracket.fact_intro (5,8,9) false hrmppppp,
                  List.forall_mem_nil _⟩
              · apply rmpppppp.excluded p
                simp only [AllHold,rmpppppp.assumptions,List.forall_mem_cons]
                exact ⟨Bracket.fact_intro (7,8,9) false hr,
                  Bracket.fact_intro (6,8,9) true hrm,
                  Bracket.fact_intro (5,6,7) true hrmp,
                  Bracket.fact_intro (0,6,7) true hrmpp,
                  Bracket.fact_intro (2,6,7) true hrmppp,
                  Bracket.fact_intro (0,8,9) true hrmpppp,
                  Bracket.fact_intro (5,8,9) true hrmppppp,
                  List.forall_mem_nil _⟩
  · rcases lt_or_gt_of_ne (p.area_ne 6 8 9 (by decide) (by decide) (by decide)) with hrp | hrp
    · apply rpm.excluded p
      simp only [AllHold,rpm.assumptions,List.forall_mem_cons]
      exact ⟨Bracket.fact_intro (7,8,9) true hr,
        Bracket.fact_intro (6,8,9) false hrp,
        List.forall_mem_nil _⟩
    · rcases lt_or_gt_of_ne (p.area_ne 4 6 7 (by decide) (by decide) (by decide)) with hrpp | hrpp
      · rcases lt_or_gt_of_ne (p.area_ne 5 6 7 (by decide) (by decide) (by decide)) with hrppm | hrppm
        · rcases lt_or_gt_of_ne (p.area_ne 0 6 7 (by decide) (by decide) (by decide)) with hrppmm | hrppmm
          · apply rppmmm.excluded p
            simp only [AllHold,rppmmm.assumptions,List.forall_mem_cons]
            exact ⟨Bracket.fact_intro (7,8,9) true hr,
              Bracket.fact_intro (6,8,9) true hrp,
              Bracket.fact_intro (4,6,7) false hrpp,
              Bracket.fact_intro (5,6,7) false hrppm,
              Bracket.fact_intro (0,6,7) false hrppmm,
              List.forall_mem_nil _⟩
          · rcases lt_or_gt_of_ne (p.area_ne 2 6 7 (by decide) (by decide) (by decide)) with hrppmmp | hrppmmp
            · apply rppmmpm.excluded p
              simp only [AllHold,rppmmpm.assumptions,List.forall_mem_cons]
              exact ⟨Bracket.fact_intro (7,8,9) true hr,
                Bracket.fact_intro (6,8,9) true hrp,
                Bracket.fact_intro (4,6,7) false hrpp,
                Bracket.fact_intro (5,6,7) false hrppm,
                Bracket.fact_intro (0,6,7) true hrppmm,
                Bracket.fact_intro (2,6,7) false hrppmmp,
                List.forall_mem_nil _⟩
            · rcases lt_or_gt_of_ne (p.area_ne 0 8 9 (by decide) (by decide) (by decide)) with hrppmmpp | hrppmmpp
              · apply rppmmppm.excluded p
                simp only [AllHold,rppmmppm.assumptions,List.forall_mem_cons]
                exact ⟨Bracket.fact_intro (7,8,9) true hr,
                  Bracket.fact_intro (6,8,9) true hrp,
                  Bracket.fact_intro (4,6,7) false hrpp,
                  Bracket.fact_intro (5,6,7) false hrppm,
                  Bracket.fact_intro (0,6,7) true hrppmm,
                  Bracket.fact_intro (2,6,7) true hrppmmp,
                  Bracket.fact_intro (0,8,9) false hrppmmpp,
                  List.forall_mem_nil _⟩
              · rcases lt_or_gt_of_ne (p.area_ne 5 8 9 (by decide) (by decide) (by decide)) with hrppmmppp | hrppmmppp
                · rcases lt_or_gt_of_ne (p.area_ne 1 8 9 (by decide) (by decide) (by decide)) with hrppmmpppm | hrppmmpppm
                  · apply rppmmpppmm.excluded p
                    simp only [AllHold,rppmmpppmm.assumptions,List.forall_mem_cons]
                    exact ⟨Bracket.fact_intro (7,8,9) true hr,
                      Bracket.fact_intro (6,8,9) true hrp,
                      Bracket.fact_intro (4,6,7) false hrpp,
                      Bracket.fact_intro (5,6,7) false hrppm,
                      Bracket.fact_intro (0,6,7) true hrppmm,
                      Bracket.fact_intro (2,6,7) true hrppmmp,
                      Bracket.fact_intro (0,8,9) true hrppmmpp,
                      Bracket.fact_intro (5,8,9) false hrppmmppp,
                      Bracket.fact_intro (1,8,9) false hrppmmpppm,
                      List.forall_mem_nil _⟩
                  · apply rppmmpppmp.excluded p
                    simp only [AllHold,rppmmpppmp.assumptions,List.forall_mem_cons]
                    exact ⟨Bracket.fact_intro (7,8,9) true hr,
                      Bracket.fact_intro (6,8,9) true hrp,
                      Bracket.fact_intro (4,6,7) false hrpp,
                      Bracket.fact_intro (5,6,7) false hrppm,
                      Bracket.fact_intro (0,6,7) true hrppmm,
                      Bracket.fact_intro (2,6,7) true hrppmmp,
                      Bracket.fact_intro (0,8,9) true hrppmmpp,
                      Bracket.fact_intro (5,8,9) false hrppmmppp,
                      Bracket.fact_intro (1,8,9) true hrppmmpppm,
                      List.forall_mem_nil _⟩
                · rcases lt_or_gt_of_ne (p.area_ne 0 5 6 (by decide) (by decide) (by decide)) with hrppmmpppp | hrppmmpppp
                  · rcases lt_or_gt_of_ne (p.area_ne 0 4 6 (by decide) (by decide) (by decide)) with hrppmmppppm | hrppmmppppm
                    · rcases lt_or_gt_of_ne (p.area_ne 0 6 8 (by decide) (by decide) (by decide)) with hrppmmppppmm | hrppmmppppmm
                      · rcases lt_or_gt_of_ne (p.area_ne 0 6 9 (by decide) (by decide) (by decide)) with hrppmmppppmmm | hrppmmppppmmm
                        · apply rppmmppppmmmm.excluded p
                          simp only [AllHold,rppmmppppmmmm.assumptions,List.forall_mem_cons]
                          exact ⟨Bracket.fact_intro (7,8,9) true hr,
                            Bracket.fact_intro (6,8,9) true hrp,
                            Bracket.fact_intro (4,6,7) false hrpp,
                            Bracket.fact_intro (5,6,7) false hrppm,
                            Bracket.fact_intro (0,6,7) true hrppmm,
                            Bracket.fact_intro (2,6,7) true hrppmmp,
                            Bracket.fact_intro (0,8,9) true hrppmmpp,
                            Bracket.fact_intro (5,8,9) true hrppmmppp,
                            Bracket.fact_intro (0,5,6) false hrppmmpppp,
                            Bracket.fact_intro (0,4,6) false hrppmmppppm,
                            Bracket.fact_intro (0,6,8) false hrppmmppppmm,
                            Bracket.fact_intro (0,6,9) false hrppmmppppmmm,
                            List.forall_mem_nil _⟩
                        · apply rppmmppppmmmp.excluded p
                          simp only [AllHold,rppmmppppmmmp.assumptions,List.forall_mem_cons]
                          exact ⟨Bracket.fact_intro (7,8,9) true hr,
                            Bracket.fact_intro (6,8,9) true hrp,
                            Bracket.fact_intro (4,6,7) false hrpp,
                            Bracket.fact_intro (5,6,7) false hrppm,
                            Bracket.fact_intro (0,6,7) true hrppmm,
                            Bracket.fact_intro (2,6,7) true hrppmmp,
                            Bracket.fact_intro (0,8,9) true hrppmmpp,
                            Bracket.fact_intro (5,8,9) true hrppmmppp,
                            Bracket.fact_intro (0,5,6) false hrppmmpppp,
                            Bracket.fact_intro (0,4,6) false hrppmmppppm,
                            Bracket.fact_intro (0,6,8) false hrppmmppppmm,
                            Bracket.fact_intro (0,6,9) true hrppmmppppmmm,
                            List.forall_mem_nil _⟩
                      · rcases lt_or_gt_of_ne (p.area_ne 1 7 8 (by decide) (by decide) (by decide)) with hrppmmppppmmp | hrppmmppppmmp
                        · apply rppmmppppmmpm.excluded p
                          simp only [AllHold,rppmmppppmmpm.assumptions,List.forall_mem_cons]
                          exact ⟨Bracket.fact_intro (7,8,9) true hr,
                            Bracket.fact_intro (6,8,9) true hrp,
                            Bracket.fact_intro (4,6,7) false hrpp,
                            Bracket.fact_intro (5,6,7) false hrppm,
                            Bracket.fact_intro (0,6,7) true hrppmm,
                            Bracket.fact_intro (2,6,7) true hrppmmp,
                            Bracket.fact_intro (0,8,9) true hrppmmpp,
                            Bracket.fact_intro (5,8,9) true hrppmmppp,
                            Bracket.fact_intro (0,5,6) false hrppmmpppp,
                            Bracket.fact_intro (0,4,6) false hrppmmppppm,
                            Bracket.fact_intro (0,6,8) true hrppmmppppmm,
                            Bracket.fact_intro (1,7,8) false hrppmmppppmmp,
                            List.forall_mem_nil _⟩
                        · apply rppmmppppmmpp.excluded p
                          simp only [AllHold,rppmmppppmmpp.assumptions,List.forall_mem_cons]
                          exact ⟨Bracket.fact_intro (7,8,9) true hr,
                            Bracket.fact_intro (6,8,9) true hrp,
                            Bracket.fact_intro (4,6,7) false hrpp,
                            Bracket.fact_intro (5,6,7) false hrppm,
                            Bracket.fact_intro (0,6,7) true hrppmm,
                            Bracket.fact_intro (2,6,7) true hrppmmp,
                            Bracket.fact_intro (0,8,9) true hrppmmpp,
                            Bracket.fact_intro (5,8,9) true hrppmmppp,
                            Bracket.fact_intro (0,5,6) false hrppmmpppp,
                            Bracket.fact_intro (0,4,6) false hrppmmppppm,
                            Bracket.fact_intro (0,6,8) true hrppmmppppmm,
                            Bracket.fact_intro (1,7,8) true hrppmmppppmmp,
                            List.forall_mem_nil _⟩
                    · apply rppmmppppmp.excluded p
                      simp only [AllHold,rppmmppppmp.assumptions,List.forall_mem_cons]
                      exact ⟨Bracket.fact_intro (7,8,9) true hr,
                        Bracket.fact_intro (6,8,9) true hrp,
                        Bracket.fact_intro (4,6,7) false hrpp,
                        Bracket.fact_intro (5,6,7) false hrppm,
                        Bracket.fact_intro (0,6,7) true hrppmm,
                        Bracket.fact_intro (2,6,7) true hrppmmp,
                        Bracket.fact_intro (0,8,9) true hrppmmpp,
                        Bracket.fact_intro (5,8,9) true hrppmmppp,
                        Bracket.fact_intro (0,5,6) false hrppmmpppp,
                        Bracket.fact_intro (0,4,6) true hrppmmppppm,
                        List.forall_mem_nil _⟩
                  · apply rppmmppppp.excluded p
                    simp only [AllHold,rppmmppppp.assumptions,List.forall_mem_cons]
                    exact ⟨Bracket.fact_intro (7,8,9) true hr,
                      Bracket.fact_intro (6,8,9) true hrp,
                      Bracket.fact_intro (4,6,7) false hrpp,
                      Bracket.fact_intro (5,6,7) false hrppm,
                      Bracket.fact_intro (0,6,7) true hrppmm,
                      Bracket.fact_intro (2,6,7) true hrppmmp,
                      Bracket.fact_intro (0,8,9) true hrppmmpp,
                      Bracket.fact_intro (5,8,9) true hrppmmppp,
                      Bracket.fact_intro (0,5,6) true hrppmmpppp,
                      List.forall_mem_nil _⟩
        · rcases lt_or_gt_of_ne (p.area_ne 0 6 7 (by decide) (by decide) (by decide)) with hrppmp | hrppmp
          · rcases lt_or_gt_of_ne (p.area_ne 5 8 9 (by decide) (by decide) (by decide)) with hrppmpm | hrppmpm
            · apply rppmpmm.excluded p
              simp only [AllHold,rppmpmm.assumptions,List.forall_mem_cons]
              exact ⟨Bracket.fact_intro (7,8,9) true hr,
                Bracket.fact_intro (6,8,9) true hrp,
                Bracket.fact_intro (4,6,7) false hrpp,
                Bracket.fact_intro (5,6,7) true hrppm,
                Bracket.fact_intro (0,6,7) false hrppmp,
                Bracket.fact_intro (5,8,9) false hrppmpm,
                List.forall_mem_nil _⟩
            · rcases lt_or_gt_of_ne (p.area_ne 3 5 7 (by decide) (by decide) (by decide)) with hrppmpmp | hrppmpmp
              · rcases lt_or_gt_of_ne (p.area_ne 0 5 6 (by decide) (by decide) (by decide)) with hrppmpmpm | hrppmpmpm
                · apply rppmpmpmm.excluded p
                  simp only [AllHold,rppmpmpmm.assumptions,List.forall_mem_cons]
                  exact ⟨Bracket.fact_intro (7,8,9) true hr,
                    Bracket.fact_intro (6,8,9) true hrp,
                    Bracket.fact_intro (4,6,7) false hrpp,
                    Bracket.fact_intro (5,6,7) true hrppm,
                    Bracket.fact_intro (0,6,7) false hrppmp,
                    Bracket.fact_intro (5,8,9) true hrppmpm,
                    Bracket.fact_intro (3,5,7) false hrppmpmp,
                    Bracket.fact_intro (0,5,6) false hrppmpmpm,
                    List.forall_mem_nil _⟩
                · rcases lt_or_gt_of_ne (p.area_ne 1 7 8 (by decide) (by decide) (by decide)) with hrppmpmpmp | hrppmpmpmp
                  · apply rppmpmpmpm.excluded p
                    simp only [AllHold,rppmpmpmpm.assumptions,List.forall_mem_cons]
                    exact ⟨Bracket.fact_intro (7,8,9) true hr,
                      Bracket.fact_intro (6,8,9) true hrp,
                      Bracket.fact_intro (4,6,7) false hrpp,
                      Bracket.fact_intro (5,6,7) true hrppm,
                      Bracket.fact_intro (0,6,7) false hrppmp,
                      Bracket.fact_intro (5,8,9) true hrppmpm,
                      Bracket.fact_intro (3,5,7) false hrppmpmp,
                      Bracket.fact_intro (0,5,6) true hrppmpmpm,
                      Bracket.fact_intro (1,7,8) false hrppmpmpmp,
                      List.forall_mem_nil _⟩
                  · apply rppmpmpmpp.excluded p
                    simp only [AllHold,rppmpmpmpp.assumptions,List.forall_mem_cons]
                    exact ⟨Bracket.fact_intro (7,8,9) true hr,
                      Bracket.fact_intro (6,8,9) true hrp,
                      Bracket.fact_intro (4,6,7) false hrpp,
                      Bracket.fact_intro (5,6,7) true hrppm,
                      Bracket.fact_intro (0,6,7) false hrppmp,
                      Bracket.fact_intro (5,8,9) true hrppmpm,
                      Bracket.fact_intro (3,5,7) false hrppmpmp,
                      Bracket.fact_intro (0,5,6) true hrppmpmpm,
                      Bracket.fact_intro (1,7,8) true hrppmpmpmp,
                      List.forall_mem_nil _⟩
              · rcases lt_or_gt_of_ne (p.area_ne 0 5 6 (by decide) (by decide) (by decide)) with hrppmpmpp | hrppmpmpp
                · apply rppmpmppm.excluded p
                  simp only [AllHold,rppmpmppm.assumptions,List.forall_mem_cons]
                  exact ⟨Bracket.fact_intro (7,8,9) true hr,
                    Bracket.fact_intro (6,8,9) true hrp,
                    Bracket.fact_intro (4,6,7) false hrpp,
                    Bracket.fact_intro (5,6,7) true hrppm,
                    Bracket.fact_intro (0,6,7) false hrppmp,
                    Bracket.fact_intro (5,8,9) true hrppmpm,
                    Bracket.fact_intro (3,5,7) true hrppmpmp,
                    Bracket.fact_intro (0,5,6) false hrppmpmpp,
                    List.forall_mem_nil _⟩
                · rcases lt_or_gt_of_ne (p.area_ne 1 7 8 (by decide) (by decide) (by decide)) with hrppmpmppp | hrppmpmppp
                  · apply rppmpmpppm.excluded p
                    simp only [AllHold,rppmpmpppm.assumptions,List.forall_mem_cons]
                    exact ⟨Bracket.fact_intro (7,8,9) true hr,
                      Bracket.fact_intro (6,8,9) true hrp,
                      Bracket.fact_intro (4,6,7) false hrpp,
                      Bracket.fact_intro (5,6,7) true hrppm,
                      Bracket.fact_intro (0,6,7) false hrppmp,
                      Bracket.fact_intro (5,8,9) true hrppmpm,
                      Bracket.fact_intro (3,5,7) true hrppmpmp,
                      Bracket.fact_intro (0,5,6) true hrppmpmpp,
                      Bracket.fact_intro (1,7,8) false hrppmpmppp,
                      List.forall_mem_nil _⟩
                  · apply rppmpmpppp.excluded p
                    simp only [AllHold,rppmpmpppp.assumptions,List.forall_mem_cons]
                    exact ⟨Bracket.fact_intro (7,8,9) true hr,
                      Bracket.fact_intro (6,8,9) true hrp,
                      Bracket.fact_intro (4,6,7) false hrpp,
                      Bracket.fact_intro (5,6,7) true hrppm,
                      Bracket.fact_intro (0,6,7) false hrppmp,
                      Bracket.fact_intro (5,8,9) true hrppmpm,
                      Bracket.fact_intro (3,5,7) true hrppmpmp,
                      Bracket.fact_intro (0,5,6) true hrppmpmpp,
                      Bracket.fact_intro (1,7,8) true hrppmpmppp,
                      List.forall_mem_nil _⟩
          · rcases lt_or_gt_of_ne (p.area_ne 2 6 7 (by decide) (by decide) (by decide)) with hrppmpp | hrppmpp
            · rcases lt_or_gt_of_ne (p.area_ne 0 8 9 (by decide) (by decide) (by decide)) with hrppmppm | hrppmppm
              · apply rppmppmm.excluded p
                simp only [AllHold,rppmppmm.assumptions,List.forall_mem_cons]
                exact ⟨Bracket.fact_intro (7,8,9) true hr,
                  Bracket.fact_intro (6,8,9) true hrp,
                  Bracket.fact_intro (4,6,7) false hrpp,
                  Bracket.fact_intro (5,6,7) true hrppm,
                  Bracket.fact_intro (0,6,7) true hrppmp,
                  Bracket.fact_intro (2,6,7) false hrppmpp,
                  Bracket.fact_intro (0,8,9) false hrppmppm,
                  List.forall_mem_nil _⟩
              · rcases lt_or_gt_of_ne (p.area_ne 5 8 9 (by decide) (by decide) (by decide)) with hrppmppmp | hrppmppmp
                · apply rppmppmpm.excluded p
                  simp only [AllHold,rppmppmpm.assumptions,List.forall_mem_cons]
                  exact ⟨Bracket.fact_intro (7,8,9) true hr,
                    Bracket.fact_intro (6,8,9) true hrp,
                    Bracket.fact_intro (4,6,7) false hrpp,
                    Bracket.fact_intro (5,6,7) true hrppm,
                    Bracket.fact_intro (0,6,7) true hrppmp,
                    Bracket.fact_intro (2,6,7) false hrppmpp,
                    Bracket.fact_intro (0,8,9) true hrppmppm,
                    Bracket.fact_intro (5,8,9) false hrppmppmp,
                    List.forall_mem_nil _⟩
                · rcases lt_or_gt_of_ne (p.area_ne 0 4 6 (by decide) (by decide) (by decide)) with hrppmppmpp | hrppmppmpp
                  · rcases lt_or_gt_of_ne (p.area_ne 2 5 6 (by decide) (by decide) (by decide)) with hrppmppmppm | hrppmppmppm
                    · apply rppmppmppmm.excluded p
                      simp only [AllHold,rppmppmppmm.assumptions,List.forall_mem_cons]
                      exact ⟨Bracket.fact_intro (7,8,9) true hr,
                        Bracket.fact_intro (6,8,9) true hrp,
                        Bracket.fact_intro (4,6,7) false hrpp,
                        Bracket.fact_intro (5,6,7) true hrppm,
                        Bracket.fact_intro (0,6,7) true hrppmp,
                        Bracket.fact_intro (2,6,7) false hrppmpp,
                        Bracket.fact_intro (0,8,9) true hrppmppm,
                        Bracket.fact_intro (5,8,9) true hrppmppmp,
                        Bracket.fact_intro (0,4,6) false hrppmppmpp,
                        Bracket.fact_intro (2,5,6) false hrppmppmppm,
                        List.forall_mem_nil _⟩
                    · rcases lt_or_gt_of_ne (p.area_ne 0 6 8 (by decide) (by decide) (by decide)) with hrppmppmppmp | hrppmppmppmp
                      · rcases lt_or_gt_of_ne (p.area_ne 0 6 9 (by decide) (by decide) (by decide)) with hrppmppmppmpm | hrppmppmppmpm
                        · apply rppmppmppmpmm.excluded p
                          simp only [AllHold,rppmppmppmpmm.assumptions,List.forall_mem_cons]
                          exact ⟨Bracket.fact_intro (7,8,9) true hr,
                            Bracket.fact_intro (6,8,9) true hrp,
                            Bracket.fact_intro (4,6,7) false hrpp,
                            Bracket.fact_intro (5,6,7) true hrppm,
                            Bracket.fact_intro (0,6,7) true hrppmp,
                            Bracket.fact_intro (2,6,7) false hrppmpp,
                            Bracket.fact_intro (0,8,9) true hrppmppm,
                            Bracket.fact_intro (5,8,9) true hrppmppmp,
                            Bracket.fact_intro (0,4,6) false hrppmppmpp,
                            Bracket.fact_intro (2,5,6) true hrppmppmppm,
                            Bracket.fact_intro (0,6,8) false hrppmppmppmp,
                            Bracket.fact_intro (0,6,9) false hrppmppmppmpm,
                            List.forall_mem_nil _⟩
                        · apply rppmppmppmpmp.excluded p
                          simp only [AllHold,rppmppmppmpmp.assumptions,List.forall_mem_cons]
                          exact ⟨Bracket.fact_intro (7,8,9) true hr,
                            Bracket.fact_intro (6,8,9) true hrp,
                            Bracket.fact_intro (4,6,7) false hrpp,
                            Bracket.fact_intro (5,6,7) true hrppm,
                            Bracket.fact_intro (0,6,7) true hrppmp,
                            Bracket.fact_intro (2,6,7) false hrppmpp,
                            Bracket.fact_intro (0,8,9) true hrppmppm,
                            Bracket.fact_intro (5,8,9) true hrppmppmp,
                            Bracket.fact_intro (0,4,6) false hrppmppmpp,
                            Bracket.fact_intro (2,5,6) true hrppmppmppm,
                            Bracket.fact_intro (0,6,8) false hrppmppmppmp,
                            Bracket.fact_intro (0,6,9) true hrppmppmppmpm,
                            List.forall_mem_nil _⟩
                      · apply rppmppmppmpp.excluded p
                        simp only [AllHold,rppmppmppmpp.assumptions,List.forall_mem_cons]
                        exact ⟨Bracket.fact_intro (7,8,9) true hr,
                          Bracket.fact_intro (6,8,9) true hrp,
                          Bracket.fact_intro (4,6,7) false hrpp,
                          Bracket.fact_intro (5,6,7) true hrppm,
                          Bracket.fact_intro (0,6,7) true hrppmp,
                          Bracket.fact_intro (2,6,7) false hrppmpp,
                          Bracket.fact_intro (0,8,9) true hrppmppm,
                          Bracket.fact_intro (5,8,9) true hrppmppmp,
                          Bracket.fact_intro (0,4,6) false hrppmppmpp,
                          Bracket.fact_intro (2,5,6) true hrppmppmppm,
                          Bracket.fact_intro (0,6,8) true hrppmppmppmp,
                          List.forall_mem_nil _⟩
                  · apply rppmppmppp.excluded p
                    simp only [AllHold,rppmppmppp.assumptions,List.forall_mem_cons]
                    exact ⟨Bracket.fact_intro (7,8,9) true hr,
                      Bracket.fact_intro (6,8,9) true hrp,
                      Bracket.fact_intro (4,6,7) false hrpp,
                      Bracket.fact_intro (5,6,7) true hrppm,
                      Bracket.fact_intro (0,6,7) true hrppmp,
                      Bracket.fact_intro (2,6,7) false hrppmpp,
                      Bracket.fact_intro (0,8,9) true hrppmppm,
                      Bracket.fact_intro (5,8,9) true hrppmppmp,
                      Bracket.fact_intro (0,4,6) true hrppmppmpp,
                      List.forall_mem_nil _⟩
            · rcases lt_or_gt_of_ne (p.area_ne 0 8 9 (by decide) (by decide) (by decide)) with hrppmppp | hrppmppp
              · apply rppmpppm.excluded p
                simp only [AllHold,rppmpppm.assumptions,List.forall_mem_cons]
                exact ⟨Bracket.fact_intro (7,8,9) true hr,
                  Bracket.fact_intro (6,8,9) true hrp,
                  Bracket.fact_intro (4,6,7) false hrpp,
                  Bracket.fact_intro (5,6,7) true hrppm,
                  Bracket.fact_intro (0,6,7) true hrppmp,
                  Bracket.fact_intro (2,6,7) true hrppmpp,
                  Bracket.fact_intro (0,8,9) false hrppmppp,
                  List.forall_mem_nil _⟩
              · rcases lt_or_gt_of_ne (p.area_ne 5 8 9 (by decide) (by decide) (by decide)) with hrppmpppp | hrppmpppp
                · apply rppmppppm.excluded p
                  simp only [AllHold,rppmppppm.assumptions,List.forall_mem_cons]
                  exact ⟨Bracket.fact_intro (7,8,9) true hr,
                    Bracket.fact_intro (6,8,9) true hrp,
                    Bracket.fact_intro (4,6,7) false hrpp,
                    Bracket.fact_intro (5,6,7) true hrppm,
                    Bracket.fact_intro (0,6,7) true hrppmp,
                    Bracket.fact_intro (2,6,7) true hrppmpp,
                    Bracket.fact_intro (0,8,9) true hrppmppp,
                    Bracket.fact_intro (5,8,9) false hrppmpppp,
                    List.forall_mem_nil _⟩
                · rcases lt_or_gt_of_ne (p.area_ne 0 4 6 (by decide) (by decide) (by decide)) with hrppmppppp | hrppmppppp
                  · rcases lt_or_gt_of_ne (p.area_ne 0 6 8 (by decide) (by decide) (by decide)) with hrppmpppppm | hrppmpppppm
                    · rcases lt_or_gt_of_ne (p.area_ne 0 6 9 (by decide) (by decide) (by decide)) with hrppmpppppmm | hrppmpppppmm
                      · apply rppmpppppmmm.excluded p
                        simp only [AllHold,rppmpppppmmm.assumptions,List.forall_mem_cons]
                        exact ⟨Bracket.fact_intro (7,8,9) true hr,
                          Bracket.fact_intro (6,8,9) true hrp,
                          Bracket.fact_intro (4,6,7) false hrpp,
                          Bracket.fact_intro (5,6,7) true hrppm,
                          Bracket.fact_intro (0,6,7) true hrppmp,
                          Bracket.fact_intro (2,6,7) true hrppmpp,
                          Bracket.fact_intro (0,8,9) true hrppmppp,
                          Bracket.fact_intro (5,8,9) true hrppmpppp,
                          Bracket.fact_intro (0,4,6) false hrppmppppp,
                          Bracket.fact_intro (0,6,8) false hrppmpppppm,
                          Bracket.fact_intro (0,6,9) false hrppmpppppmm,
                          List.forall_mem_nil _⟩
                      · apply rppmpppppmmp.excluded p
                        simp only [AllHold,rppmpppppmmp.assumptions,List.forall_mem_cons]
                        exact ⟨Bracket.fact_intro (7,8,9) true hr,
                          Bracket.fact_intro (6,8,9) true hrp,
                          Bracket.fact_intro (4,6,7) false hrpp,
                          Bracket.fact_intro (5,6,7) true hrppm,
                          Bracket.fact_intro (0,6,7) true hrppmp,
                          Bracket.fact_intro (2,6,7) true hrppmpp,
                          Bracket.fact_intro (0,8,9) true hrppmppp,
                          Bracket.fact_intro (5,8,9) true hrppmpppp,
                          Bracket.fact_intro (0,4,6) false hrppmppppp,
                          Bracket.fact_intro (0,6,8) false hrppmpppppm,
                          Bracket.fact_intro (0,6,9) true hrppmpppppmm,
                          List.forall_mem_nil _⟩
                    · rcases lt_or_gt_of_ne (p.area_ne 1 7 8 (by decide) (by decide) (by decide)) with hrppmpppppmp | hrppmpppppmp
                      · apply rppmpppppmpm.excluded p
                        simp only [AllHold,rppmpppppmpm.assumptions,List.forall_mem_cons]
                        exact ⟨Bracket.fact_intro (7,8,9) true hr,
                          Bracket.fact_intro (6,8,9) true hrp,
                          Bracket.fact_intro (4,6,7) false hrpp,
                          Bracket.fact_intro (5,6,7) true hrppm,
                          Bracket.fact_intro (0,6,7) true hrppmp,
                          Bracket.fact_intro (2,6,7) true hrppmpp,
                          Bracket.fact_intro (0,8,9) true hrppmppp,
                          Bracket.fact_intro (5,8,9) true hrppmpppp,
                          Bracket.fact_intro (0,4,6) false hrppmppppp,
                          Bracket.fact_intro (0,6,8) true hrppmpppppm,
                          Bracket.fact_intro (1,7,8) false hrppmpppppmp,
                          List.forall_mem_nil _⟩
                      · apply rppmpppppmpp.excluded p
                        simp only [AllHold,rppmpppppmpp.assumptions,List.forall_mem_cons]
                        exact ⟨Bracket.fact_intro (7,8,9) true hr,
                          Bracket.fact_intro (6,8,9) true hrp,
                          Bracket.fact_intro (4,6,7) false hrpp,
                          Bracket.fact_intro (5,6,7) true hrppm,
                          Bracket.fact_intro (0,6,7) true hrppmp,
                          Bracket.fact_intro (2,6,7) true hrppmpp,
                          Bracket.fact_intro (0,8,9) true hrppmppp,
                          Bracket.fact_intro (5,8,9) true hrppmpppp,
                          Bracket.fact_intro (0,4,6) false hrppmppppp,
                          Bracket.fact_intro (0,6,8) true hrppmpppppm,
                          Bracket.fact_intro (1,7,8) true hrppmpppppmp,
                          List.forall_mem_nil _⟩
                  · apply rppmpppppp.excluded p
                    simp only [AllHold,rppmpppppp.assumptions,List.forall_mem_cons]
                    exact ⟨Bracket.fact_intro (7,8,9) true hr,
                      Bracket.fact_intro (6,8,9) true hrp,
                      Bracket.fact_intro (4,6,7) false hrpp,
                      Bracket.fact_intro (5,6,7) true hrppm,
                      Bracket.fact_intro (0,6,7) true hrppmp,
                      Bracket.fact_intro (2,6,7) true hrppmpp,
                      Bracket.fact_intro (0,8,9) true hrppmppp,
                      Bracket.fact_intro (5,8,9) true hrppmpppp,
                      Bracket.fact_intro (0,4,6) true hrppmppppp,
                      List.forall_mem_nil _⟩
      · rcases lt_or_gt_of_ne (p.area_ne 0 6 7 (by decide) (by decide) (by decide)) with hrppp | hrppp
        · rcases lt_or_gt_of_ne (p.area_ne 5 8 9 (by decide) (by decide) (by decide)) with hrpppm | hrpppm
          · apply rpppmm.excluded p
            simp only [AllHold,rpppmm.assumptions,List.forall_mem_cons]
            exact ⟨Bracket.fact_intro (7,8,9) true hr,
              Bracket.fact_intro (6,8,9) true hrp,
              Bracket.fact_intro (4,6,7) true hrpp,
              Bracket.fact_intro (0,6,7) false hrppp,
              Bracket.fact_intro (5,8,9) false hrpppm,
              List.forall_mem_nil _⟩
          · rcases lt_or_gt_of_ne (p.area_ne 3 5 7 (by decide) (by decide) (by decide)) with hrpppmp | hrpppmp
            · rcases lt_or_gt_of_ne (p.area_ne 0 5 6 (by decide) (by decide) (by decide)) with hrpppmpm | hrpppmpm
              · rcases lt_or_gt_of_ne (p.area_ne 0 4 6 (by decide) (by decide) (by decide)) with hrpppmpmm | hrpppmpmm
                · apply rpppmpmmm.excluded p
                  simp only [AllHold,rpppmpmmm.assumptions,List.forall_mem_cons]
                  exact ⟨Bracket.fact_intro (7,8,9) true hr,
                    Bracket.fact_intro (6,8,9) true hrp,
                    Bracket.fact_intro (4,6,7) true hrpp,
                    Bracket.fact_intro (0,6,7) false hrppp,
                    Bracket.fact_intro (5,8,9) true hrpppm,
                    Bracket.fact_intro (3,5,7) false hrpppmp,
                    Bracket.fact_intro (0,5,6) false hrpppmpm,
                    Bracket.fact_intro (0,4,6) false hrpppmpmm,
                    List.forall_mem_nil _⟩
                · rcases lt_or_gt_of_ne (p.area_ne 0 4 7 (by decide) (by decide) (by decide)) with hrpppmpmmp | hrpppmpmmp
                  · rcases lt_or_gt_of_ne (p.area_ne 2 5 6 (by decide) (by decide) (by decide)) with hrpppmpmmpm | hrpppmpmmpm
                    · apply rpppmpmmpmm.excluded p
                      simp only [AllHold,rpppmpmmpmm.assumptions,List.forall_mem_cons]
                      exact ⟨Bracket.fact_intro (7,8,9) true hr,
                        Bracket.fact_intro (6,8,9) true hrp,
                        Bracket.fact_intro (4,6,7) true hrpp,
                        Bracket.fact_intro (0,6,7) false hrppp,
                        Bracket.fact_intro (5,8,9) true hrpppm,
                        Bracket.fact_intro (3,5,7) false hrpppmp,
                        Bracket.fact_intro (0,5,6) false hrpppmpm,
                        Bracket.fact_intro (0,4,6) true hrpppmpmm,
                        Bracket.fact_intro (0,4,7) false hrpppmpmmp,
                        Bracket.fact_intro (2,5,6) false hrpppmpmmpm,
                        List.forall_mem_nil _⟩
                    · apply rpppmpmmpmp.excluded p
                      simp only [AllHold,rpppmpmmpmp.assumptions,List.forall_mem_cons]
                      exact ⟨Bracket.fact_intro (7,8,9) true hr,
                        Bracket.fact_intro (6,8,9) true hrp,
                        Bracket.fact_intro (4,6,7) true hrpp,
                        Bracket.fact_intro (0,6,7) false hrppp,
                        Bracket.fact_intro (5,8,9) true hrpppm,
                        Bracket.fact_intro (3,5,7) false hrpppmp,
                        Bracket.fact_intro (0,5,6) false hrpppmpm,
                        Bracket.fact_intro (0,4,6) true hrpppmpmm,
                        Bracket.fact_intro (0,4,7) false hrpppmpmmp,
                        Bracket.fact_intro (2,5,6) true hrpppmpmmpm,
                        List.forall_mem_nil _⟩
                  · apply rpppmpmmpp.excluded p
                    simp only [AllHold,rpppmpmmpp.assumptions,List.forall_mem_cons]
                    exact ⟨Bracket.fact_intro (7,8,9) true hr,
                      Bracket.fact_intro (6,8,9) true hrp,
                      Bracket.fact_intro (4,6,7) true hrpp,
                      Bracket.fact_intro (0,6,7) false hrppp,
                      Bracket.fact_intro (5,8,9) true hrpppm,
                      Bracket.fact_intro (3,5,7) false hrpppmp,
                      Bracket.fact_intro (0,5,6) false hrpppmpm,
                      Bracket.fact_intro (0,4,6) true hrpppmpmm,
                      Bracket.fact_intro (0,4,7) true hrpppmpmmp,
                      List.forall_mem_nil _⟩
              · apply rpppmpmp.excluded p
                simp only [AllHold,rpppmpmp.assumptions,List.forall_mem_cons]
                exact ⟨Bracket.fact_intro (7,8,9) true hr,
                  Bracket.fact_intro (6,8,9) true hrp,
                  Bracket.fact_intro (4,6,7) true hrpp,
                  Bracket.fact_intro (0,6,7) false hrppp,
                  Bracket.fact_intro (5,8,9) true hrpppm,
                  Bracket.fact_intro (3,5,7) false hrpppmp,
                  Bracket.fact_intro (0,5,6) true hrpppmpm,
                  List.forall_mem_nil _⟩
            · rcases lt_or_gt_of_ne (p.area_ne 0 5 6 (by decide) (by decide) (by decide)) with hrpppmpp | hrpppmpp
              · apply rpppmppm.excluded p
                simp only [AllHold,rpppmppm.assumptions,List.forall_mem_cons]
                exact ⟨Bracket.fact_intro (7,8,9) true hr,
                  Bracket.fact_intro (6,8,9) true hrp,
                  Bracket.fact_intro (4,6,7) true hrpp,
                  Bracket.fact_intro (0,6,7) false hrppp,
                  Bracket.fact_intro (5,8,9) true hrpppm,
                  Bracket.fact_intro (3,5,7) true hrpppmp,
                  Bracket.fact_intro (0,5,6) false hrpppmpp,
                  List.forall_mem_nil _⟩
              · apply rpppmppp.excluded p
                simp only [AllHold,rpppmppp.assumptions,List.forall_mem_cons]
                exact ⟨Bracket.fact_intro (7,8,9) true hr,
                  Bracket.fact_intro (6,8,9) true hrp,
                  Bracket.fact_intro (4,6,7) true hrpp,
                  Bracket.fact_intro (0,6,7) false hrppp,
                  Bracket.fact_intro (5,8,9) true hrpppm,
                  Bracket.fact_intro (3,5,7) true hrpppmp,
                  Bracket.fact_intro (0,5,6) true hrpppmpp,
                  List.forall_mem_nil _⟩
        · apply rpppp.excluded p
          simp only [AllHold,rpppp.assumptions,List.forall_mem_cons]
          exact ⟨Bracket.fact_intro (7,8,9) true hr,
            Bracket.fact_intro (6,8,9) true hrp,
            Bracket.fact_intro (4,6,7) true hrpp,
            Bracket.fact_intro (0,6,7) true hrppp,
            List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerUpperSidePair
