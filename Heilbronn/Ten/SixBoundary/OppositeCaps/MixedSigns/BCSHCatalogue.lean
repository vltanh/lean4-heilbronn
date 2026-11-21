module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHRmmmpm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHRmmmpp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHRmmpmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHRpmpmm

/-! The printed case splits for the BC/SH crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨4,1,7,by decide,by decide,by decide⟩ (
      .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
          .sign ⟨0,5,7,by decide,by decide,by decide⟩ (
              .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rmmmmm") (.terminal "rmmmmp")) (
                  .sign ⟨0,6,8,by decide,by decide,by decide⟩ (.terminal "rmmmpm") (.terminal "rmmmpp"))) (
              .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
                  .sign ⟨0,7,9,by decide,by decide,by decide⟩ (.terminal "rmmpmm") (.terminal "rmmpmp")) (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                          .sign ⟨0,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rmmppmmmm") (.terminal "rmmppmmmp")) (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rmmppmmpm") (.terminal "rmmppmmpp"))) (
                          .sign ⟨0,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rmmppmpmm") (.terminal "rmmppmpmp")) (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rmmppmppm") (.terminal "rmmppmppp")))) (.terminal "rmmppp")))) (.terminal "rmp")) (
      .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
          .sign ⟨0,5,7,by decide,by decide,by decide⟩ (
              .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
                  .sign ⟨0,4,7,by decide,by decide,by decide⟩ (.terminal "rpmmmm") (.terminal "rpmmmp")) (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,4,7,by decide,by decide,by decide⟩ (
                          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (.terminal "rpmmpmmm") (
                              .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmpmmpm") (.terminal "rpmmpmmpp"))) (
                          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rpmmpmpmm") (
                                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (.terminal "rpmmpmpmpm") (.terminal "rpmmpmpmpp"))) (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmpmppmm") (
                                      .sign ⟨2,6,8,by decide,by decide,by decide⟩ (.terminal "rpmmpmppmpm") (.terminal "rpmmpmppmpp"))) (
                                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                      .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmpmpppmm") (.terminal "rpmmpmpppmp")) (.terminal "rpmmpmpppp"))))) (.terminal "rpmmpp"))) (
              .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
                  .sign ⟨0,7,9,by decide,by decide,by decide⟩ (.terminal "rpmpmm") (.terminal "rpmpmp")) (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                          .sign ⟨0,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rpmppmmmm") (.terminal "rpmppmmmp")) (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rpmppmmpmm") (.terminal "rpmppmmpmp")) (
                                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                      .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rpmppmmppmm") (.terminal "rpmppmmppmp")) (
                                      .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rpmppmmpppm") (.terminal "rpmppmmpppp"))))) (
                          .sign ⟨0,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rpmppmpmm") (.terminal "rpmppmpmp")) (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨2,6,8,by decide,by decide,by decide⟩ (.terminal "rpmppmppmm") (.terminal "rpmppmppmp")) (
                                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (.terminal "rpmppmpppm") (.terminal "rpmppmpppp"))))) (.terminal "rpmppp")))) (.terminal "rpp"))

def closedLeaves : List String :=
  ["rmp","rpp","rpmmpp","rmmmpm","rmmmpp","rmmpmm","rpmpmm"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with hn | hn | hn | hn | hn | hn | hn
  · exact rmp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmp") (test := (0,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact rpp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpp") (test := (0,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact rpmmpp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (0,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmmmpm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmmmpm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmpm") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmpm") (test := (0,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmpm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmpm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rmmmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmmmpp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmpp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmpp") (test := (0,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmpp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmpp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmmpmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmmpmm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmpmm") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmpmm") (test := (0,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmpmm") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmpmm") (test := (0,7,9)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rpmpmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (0,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (0,7,9)) (sg := false) hr hn hpath.1 (by decide +kernel))

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Catalogue
