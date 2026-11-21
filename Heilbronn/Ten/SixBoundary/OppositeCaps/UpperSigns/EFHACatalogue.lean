module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EFHA

/-! The printed case splits for the EF/HA crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨4,1,6,by decide,by decide,by decide⟩ (
      .sign ⟨0,7,9,by decide,by decide,by decide⟩ (
          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rmmmm") (
                  .sign ⟨4,6,9,by decide,by decide,by decide⟩ (.terminal "rmmmpm") (.terminal "rmmmpp"))) (.terminal "rmmp")) (
          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
              .sign ⟨2,7,9,by decide,by decide,by decide⟩ (
                  .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rmpmmm") (
                      .sign ⟨4,6,9,by decide,by decide,by decide⟩ (
                          .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rmpmmpmm") (.terminal "rmpmmpmp")) (.terminal "rmpmmpp"))) (
                  .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rmpmpm") (
                      .sign ⟨3,6,9,by decide,by decide,by decide⟩ (.terminal "rmpmppm") (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨4,6,9,by decide,by decide,by decide⟩ (.terminal "rmpmpppmm") (.terminal "rmpmpppmp")) (.terminal "rmpmpppp"))))) (
              .sign ⟨2,7,9,by decide,by decide,by decide⟩ (
                  .sign ⟨4,6,9,by decide,by decide,by decide⟩ (.terminal "rmppmm") (.terminal "rmppmp")) (
                  .sign ⟨3,6,9,by decide,by decide,by decide⟩ (.terminal "rmpppm") (.terminal "rmpppp"))))) (.terminal "rp")

def closedLeaves : List String :=
  []

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : UpperPlacement a h b c e f X)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp [closedLeaves] at he

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.EF_HA.Catalogue
