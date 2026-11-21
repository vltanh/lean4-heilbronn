module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESHGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESHRpmpp

/-! The printed case splits for the RE/SH crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨4,1,7,by decide,by decide,by decide⟩ (
      .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
          .sign ⟨0,5,7,by decide,by decide,by decide⟩ (
              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rmmmmm") (.terminal "rmmmmp")) (
                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                      .sign ⟨2,7,9,by decide,by decide,by decide⟩ (
                          .sign ⟨3,5,6,by decide,by decide,by decide⟩ (
                              .sign ⟨5,6,8,by decide,by decide,by decide⟩ (.terminal "rmmmpmmmm") (.terminal "rmmmpmmmp")) (.terminal "rmmmpmmp")) (
                          .sign ⟨3,5,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (
                                  .sign ⟨5,6,8,by decide,by decide,by decide⟩ (.terminal "rmmmpmpmmm") (.terminal "rmmmpmpmmp")) (.terminal "rmmmpmpmp")) (.terminal "rmmmpmpp"))) (.terminal "rmmmpp"))) (
              .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                  .sign ⟨0,7,9,by decide,by decide,by decide⟩ (.terminal "rmmpmm") (
                      .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                          .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rmmpmpmm") (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rmmpmpmpm") (.terminal "rmmpmpmpp"))) (
                          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                              .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rmmpmppmm") (
                                  .sign ⟨3,5,6,by decide,by decide,by decide⟩ (
                                      .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmmpmppmpmm") (.terminal "rmmpmppmpmp")) (.terminal "rmmpmppmpp"))) (.terminal "rmmpmppp")))) (
                  .sign ⟨0,7,9,by decide,by decide,by decide⟩ (.terminal "rmmppm") (
                      .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                          .sign ⟨2,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rmmpppmmm") (.terminal "rmmpppmmp")) (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rmmpppmpm") (
                                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmmpppmppm") (.terminal "rmmpppmppp")))) (.terminal "rmmpppp"))))) (.terminal "rmp")) (
      .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
          .sign ⟨0,5,7,by decide,by decide,by decide⟩ (
              .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                  .sign ⟨0,4,7,by decide,by decide,by decide⟩ (.terminal "rpmmmm") (.terminal "rpmmmp")) (.terminal "rpmmp")) (
              .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                  .sign ⟨0,7,9,by decide,by decide,by decide⟩ (.terminal "rpmpmm") (.terminal "rpmpmp")) (.terminal "rpmpp"))) (.terminal "rpp"))

def closedLeaves : List String :=
  ["rmp","rpp","rpmmp","rmmmpp","rpmpp"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with hn | hn | hn | hn | hn
  · exact rmp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmp") (test := (0,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact rpp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpp") (test := (0,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact rpmmp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmp") (test := (0,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact rmmmpp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmmmpp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmpp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmpp") (test := (0,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmpp") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmpp") (test := (2,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rpmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmpp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpp") (test := (0,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel))

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Catalogue
