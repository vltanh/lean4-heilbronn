module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA

/-! The printed case splits for the HA/RE crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
      .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
              .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                  .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rmmmmm") (.terminal "rmmmmp")) (.terminal "rmmmp")) (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (.terminal "rmmpmm") (.terminal "rmmpmp")) (.terminal "rmmpp"))) (
          .sign ⟨2,4,7,by decide,by decide,by decide⟩ (
              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmpmmm") (.terminal "rmpmmp")) (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                      .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rmpmpmmmm") (
                                  .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                      .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rmpmpmmmpmm") (.terminal "rmpmpmmmpmp")) (.terminal "rmpmpmmmpp"))) (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmpmmpm") (.terminal "rmpmpmmpp"))) (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rmpmpmpmm") (
                                  .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                      .sign ⟨7,8,9,by decide,by decide,by decide⟩ (
                                          .coord 12 (125907/400000) (.terminal "rmpmpmpmpmmL") (.terminal "rmpmpmpmpmmH")) (.terminal "rmpmpmpmpmp")) (.terminal "rmpmpmpmpp"))) (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmpmppm") (
                                  .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rmpmpmpppm") (.terminal "rmpmpmpppp"))))) (.terminal "rmpmpp"))) (
              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (.terminal "rmppm") (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                      .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rmpppmmmm") (
                                  .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                      .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rmpppmmmpmm") (.terminal "rmpppmmmpmp")) (.terminal "rmpppmmmpp"))) (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (
                                  .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rmpppmmpmm") (.terminal "rmpppmmpmp")) (
                                  .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                      .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rmpppmmppmm") (
                                          .coord 9 (972471/2000000) (
                                              .coord 1 (152913/500000) (.terminal "rmpppmmppmpLL") (.terminal "rmpppmmppmpLH")) (.terminal "rmpppmmppmpH"))) (.terminal "rmpppmmppp")))) (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rmpppmpmm") (.terminal "rmpppmpmp")) (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmpppmppm") (
                                  .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                      .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rmpppmpppmm") (.terminal "rmpppmpppmp")) (.terminal "rmpppmpppp"))))) (.terminal "rmpppp"))))) (
      .sign ⟨0,4,7,by decide,by decide,by decide⟩ (
          .sign ⟨0,6,9,by decide,by decide,by decide⟩ (
              .sign ⟨2,4,7,by decide,by decide,by decide⟩ (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (.terminal "rpmmmm") (.terminal "rpmmmp")) (
                  .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmpm") (.terminal "rpmmpp"))) (
              .sign ⟨2,4,7,by decide,by decide,by decide⟩ (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                      .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rpmpmmmmm") (
                                  .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rpmpmmmmpm") (.terminal "rpmpmmmmpp"))) (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpmpmmmpm") (
                                  .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                      .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rpmpmmmppmm") (.terminal "rpmpmmmppmp")) (.terminal "rpmpmmmppp")))) (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rpmpmmpmm") (.terminal "rpmpmmpmp")) (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpmpmmppm") (
                                  .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                      .sign ⟨7,8,9,by decide,by decide,by decide⟩ (
                                          .coord 3 (74187017/100400000) (.terminal "rpmpmmpppmmL") (
                                              .coord 11 (120948109/502000000) (.terminal "rpmpmmpppmmHL") (.terminal "rpmpmmpppmmHH"))) (.terminal "rpmpmmpppmp")) (.terminal "rpmpmmpppp"))))) (.terminal "rpmpmp")) (
                  .sign ⟨2,5,7,by decide,by decide,by decide⟩ (
                      .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                          .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                              .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpmppmmmm") (
                                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpmppmmmpm") (
                                      .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                          .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rpmppmmmppmm") (
                                              .coord 9 (61073/125000) (.terminal "rpmppmmmppmpL") (.terminal "rpmppmmmppmpH"))) (.terminal "rpmppmmmppp")))) (
                              .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpmppmmpm") (
                                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpmppmmppm") (.terminal "rpmppmmppp")))) (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rpmppmpmm") (.terminal "rpmppmpmp")) (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpmppmppm") (.terminal "rpmppmppp")))) (
                      .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                          .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpmpppmmm") (.terminal "rpmpppmmp")) (.terminal "rpmpppmp")) (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rpmppppmm") (.terminal "rpmppppmp")) (
                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rpmpppppm") (.terminal "rpmpppppp"))))))) (
          .sign ⟨0,6,9,by decide,by decide,by decide⟩ (
              .sign ⟨2,5,7,by decide,by decide,by decide⟩ (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (.terminal "rppmmm") (.terminal "rppmmp")) (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (.terminal "rppmpm") (.terminal "rppmpp"))) (
              .sign ⟨2,5,7,by decide,by decide,by decide⟩ (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                      .sign ⟨2,6,9,by decide,by decide,by decide⟩ (.terminal "rpppmmm") (.terminal "rpppmmp")) (.terminal "rpppmp")) (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (.terminal "rppppm") (.terminal "rppppp")))))

def closedLeaves : List String :=
  []

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : MixedPlacement a h b c e f X)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp [closedLeaves] at he

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Catalogue
