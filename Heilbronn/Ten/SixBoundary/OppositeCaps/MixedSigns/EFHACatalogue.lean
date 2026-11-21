module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EFHA

/-! The printed case splits for the HA/EF crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨4,1,7,by decide,by decide,by decide⟩ (
      .sign ⟨0,6,9,by decide,by decide,by decide⟩ (
          .sign ⟨2,5,7,by decide,by decide,by decide⟩ (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmmmmm") (.terminal "rmmmmp")) (.terminal "rmmmp")) (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmmpmm") (.terminal "rmmpmp")) (.terminal "rmmpp"))) (
          .sign ⟨2,5,7,by decide,by decide,by decide⟩ (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                          .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmmmmm") (.terminal "rmpmmmmp")) (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmmmpm") (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmmmppm") (.terminal "rmpmmmppp")))) (
                      .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmmpm") (.terminal "rmpmmpp"))) (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmpmpm") (.terminal "rmpmpp"))) (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (.terminal "rmppmm") (.terminal "rmppmp")) (
                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmpppm") (.terminal "rmpppp"))))) (
      .sign ⟨0,6,9,by decide,by decide,by decide⟩ (
          .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rpmm") (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (.terminal "rpmpm") (.terminal "rpmpp"))) (
          .sign ⟨2,5,7,by decide,by decide,by decide⟩ (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (.terminal "rppmmm") (.terminal "rppmmp")) (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rppmpm") (.terminal "rppmpp"))) (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (.terminal "rpppmm") (.terminal "rpppmp")) (
                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rppppm") (.terminal "rppppp")))))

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

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.EF_HA.Catalogue
