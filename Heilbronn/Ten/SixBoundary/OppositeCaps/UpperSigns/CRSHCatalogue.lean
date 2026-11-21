module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHRppmpp

/-! The printed case splits for the CR/SH crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨4,1,6,by decide,by decide,by decide⟩ (.terminal "rm") (
      .sign ⟨4,1,7,by decide,by decide,by decide⟩ (
          .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
              .sign ⟨0,5,7,by decide,by decide,by decide⟩ (
                  .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                      .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                          .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmmmmm") (
                              .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmmmmpm") (.terminal "rpmmmmmpp"))) (
                          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                              .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmmmpmm") (.terminal "rpmmmmpmp")) (.terminal "rpmmmmpp"))) (
                      .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                          .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmmpmm") (
                              .sign ⟨2,6,8,by decide,by decide,by decide⟩ (.terminal "rpmmmpmpm") (.terminal "rpmmmpmpp"))) (
                          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                              .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmmppmm") (.terminal "rpmmmppmp")) (.terminal "rpmmmppp")))) (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                          .sign ⟨0,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmpmmm") (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmpmmpmm") (.terminal "rpmmpmmpmp")) (
                                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                      .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmpmmppmm") (.terminal "rpmmpmmppmp")) (.terminal "rpmmpmmppp")))) (
                          .sign ⟨0,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmpmpm") (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rpmmpmppm") (.terminal "rpmmpmppp")))) (
                      .sign ⟨0,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmppm") (.terminal "rpmmppp")))) (.terminal "rpmp")) (
          .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
              .sign ⟨0,5,7,by decide,by decide,by decide⟩ (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,4,7,by decide,by decide,by decide⟩ (
                          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (.terminal "rppmmmmm") (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rppmmmmpm") (.terminal "rppmmmmpp"))) (
                          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rppmmmpmmm") (
                                      .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rppmmmpmmpm") (
                                          .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rppmmmpmmppm") (.terminal "rppmmmpmmppp")))) (
                                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                      .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rppmmmpmpmm") (.terminal "rppmmmpmpmp")) (.terminal "rppmmmpmpp"))) (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rppmmmppmm") (
                                      .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
                                          .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rppmmmppmpmm") (
                                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rppmmmppmpmpm") (.terminal "rppmmmppmpmpp"))) (.terminal "rppmmmppmpp"))) (
                                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                      .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rppmmmpppmm") (.terminal "rppmmmpppmp")) (.terminal "rppmmmpppp"))))) (.terminal "rppmmp")) (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                          .sign ⟨0,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rppmpmmmm") (.terminal "rppmpmmmp")) (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rppmpmmpmm") (
                                      .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rppmpmmpmpm") (
                                          .coord 12 (76729191/251000000) (
                                              .coord 11 (153259841/502000000) (.terminal "rppmpmmpmppLL") (.terminal "rppmpmmpmppLH")) (
                                              .coord 11 (144339/500000) (.terminal "rppmpmmpmppHL") (.terminal "rppmpmmpmppHH"))))) (
                                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                      .sign ⟨2,7,9,by decide,by decide,by decide⟩ (
                                          .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rppmpmmppmmm") (.terminal "rppmpmmppmmp")) (.terminal "rppmpmmppmp")) (.terminal "rppmpmmppp")))) (
                          .sign ⟨0,7,9,by decide,by decide,by decide⟩ (.terminal "rppmpmpm") (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
                                      .sign ⟨2,7,9,by decide,by decide,by decide⟩ (.terminal "rppmpmppmmm") (.terminal "rppmpmppmmp")) (.terminal "rppmpmppmp")) (.terminal "rppmpmppp")))) (.terminal "rppmpp"))) (.terminal "rppp")))

def closedLeaves : List String :=
  ["rm","rpmp","rppp","rppmmp","rppmpp"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with hn | hn | hn | hn | hn
  · exact rm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rm") (test := (4,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact rpmp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmp") (test := (0,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact rppp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppp") (test := (0,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact rppmmp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (0,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (0,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel))

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Catalogue
