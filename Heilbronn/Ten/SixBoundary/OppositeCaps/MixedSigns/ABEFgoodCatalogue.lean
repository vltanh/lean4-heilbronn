module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFgoodGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SharpProjection

/-! The printed case splits for the AB/EF crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.Cataloguegood

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨4,1,7,by decide,by decide,by decide⟩ (
      .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (.terminal "rmmm") (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (.terminal "rmmpmm") (.terminal "rmmpmp")) (.terminal "rmmpp"))) (
          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (.terminal "rmpmm") (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                      .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmpmmmm") (.terminal "rmpmpmmmp")) (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmpmmpm") (.terminal "rmpmpmmpp"))) (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmpmpmm") (.terminal "rmpmpmpmp")) (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmpmppm") (
                                  .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmpmpppm") (.terminal "rmpmpmpppp"))))) (.terminal "rmpmpp"))) (
              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (.terminal "rmppm") (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                      .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmpppmmmm") (.terminal "rmpppmmmp")) (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmpppmmpm") (.terminal "rmpppmmpp"))) (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmpppmpmm") (.terminal "rmpppmpmp")) (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmpppmppm") (.terminal "rmpppmppp")))) (.terminal "rmpppp"))))) (
      .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (.terminal "rpmm") (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (.terminal "rpmpmm") (.terminal "rpmpmp")) (.terminal "rpmpp"))) (
          .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
              .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                      .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rppmmmmmm") (.terminal "rppmmmmmp")) (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rppmmmmpm") (
                                  .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rppmmmmppm") (.terminal "rppmmmmppp")))) (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rppmmmpmm") (.terminal "rppmmmpmp")) (.terminal "rppmmmpp"))) (.terminal "rppmmp")) (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                      .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rppmpmmmm") (.terminal "rppmpmmmp")) (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rppmpmmpm") (.terminal "rppmpmmpp"))) (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rppmpmpmm") (.terminal "rppmpmpmp")) (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rppmpmppm") (
                                  .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rppmpmpppm") (.terminal "rppmpmpppp"))))) (.terminal "rppmpp"))) (.terminal "rppp")))

def closedLeaves : List String :=
  ["rmmm","rpmm","rppp","rmpmm","rmppm","rppmmmpp"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hx : b ≤ (X 0).1) (hy : a ≤ (X 0).2)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with hn | hn | hn | hn | hn | hn
  · exact rmmm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmmm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmm") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmm") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact rpmm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmm") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmm") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact rppp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact rmpmm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmm") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact rmppm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmppm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppm") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · have ha := (CaseTree.route_sign (t := tree) (name := "rppmmmpp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel))
    have hb := (CaseTree.route_sign (t := tree) (name := "rppmmmpp") (test := (2,6,9)) (sg := true) hr hn hpath.1 (by decide +kernel))
    have ha' : 0 < sarea (0,a) (X 2) (X 0) := by
      rw [sarea_swap₂₃]; exact neg_pos.mpr ha
    have hb' : sarea (b,0) (X 3) (X 0) < 0 := by
      rw [sarea_swap₂₃]; exact neg_lt_zero.mpr hb
    exact p.abef_projection_excluded hc ha' hb'
      (CaseTree.route_sign (t := tree) (name := "rppmmmpp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmpp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) hx hy

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.Cataloguegood
