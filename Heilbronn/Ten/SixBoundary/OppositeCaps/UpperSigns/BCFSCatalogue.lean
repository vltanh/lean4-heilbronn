module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCFSRppmpp

/-! The printed case splits for the BC/FS crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Catalogue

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
                              .sign ⟨3,6,9,by decide,by decide,by decide⟩ (
                                  .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmmmmpmm") (.terminal "rpmmmmmpmp")) (.terminal "rpmmmmmpp"))) (
                          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,6,9,by decide,by decide,by decide⟩ (
                                  .sign ⟨4,7,9,by decide,by decide,by decide⟩ (
                                      .sign ⟨1,6,8,by decide,by decide,by decide⟩ (
                                          .coord 0 (697831/2000000) (.terminal "rpmmmmpmmmmL") (.terminal "rpmmmmpmmmmH")) (
                                          .sign ⟨7,8,9,by decide,by decide,by decide⟩ (
                                              .coord 8 (498021/1000000) (.terminal "rpmmmmpmmmpmL") (
                                                  .coord 3 (331582803/502000000) (.terminal "rpmmmmpmmmpmHL") (.terminal "rpmmmmpmmmpmHH"))) (.terminal "rpmmmmpmmmpp"))) (.terminal "rpmmmmpmmp")) (.terminal "rpmmmmpmp")) (.terminal "rpmmmmpp"))) (
                      .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                          .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmmpmm") (
                              .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
                                  .sign ⟨3,6,9,by decide,by decide,by decide⟩ (
                                      .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmmpmpmmm") (.terminal "rpmmmpmpmmp")) (.terminal "rpmmmpmpmp")) (.terminal "rpmmmpmpp"))) (
                          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,6,9,by decide,by decide,by decide⟩ (
                                  .sign ⟨4,7,9,by decide,by decide,by decide⟩ (
                                      .sign ⟨7,8,9,by decide,by decide,by decide⟩ (
                                          .coord 8 (7818/15625) (.terminal "rpmmmppmmmmL") (
                                              .coord 5 (650291/1000000) (.terminal "rpmmmppmmmmHL") (.terminal "rpmmmppmmmmHH"))) (
                                          .coord 8 (198269/400000) (
                                              .coord 11 (240561/687500) (.terminal "rpmmmppmmmpLL") (.terminal "rpmmmppmmmpLH")) (
                                              .coord 5 (325103/500000) (.terminal "rpmmmppmmmpHL") (.terminal "rpmmmppmmmpHH")))) (.terminal "rpmmmppmmp")) (.terminal "rpmmmppmp")) (.terminal "rpmmmppp")))) (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                          .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,6,9,by decide,by decide,by decide⟩ (
                                  .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmpmmmmm") (.terminal "rpmmpmmmmp")) (.terminal "rpmmpmmmp")) (
                              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨3,6,9,by decide,by decide,by decide⟩ (
                                      .sign ⟨4,7,9,by decide,by decide,by decide⟩ (
                                          .sign ⟨1,6,8,by decide,by decide,by decide⟩ (.terminal "rpmmpmmpmmmm") (
                                              .sign ⟨7,8,9,by decide,by decide,by decide⟩ (
                                                  .coord 1 (582613/2000000) (
                                                      .coord 7 (749529/2000000) (.terminal "rpmmpmmpmmmpmLL") (.terminal "rpmmpmmpmmmpmLH")) (.terminal "rpmmpmmpmmmpmH")) (.terminal "rpmmpmmpmmmpp"))) (.terminal "rpmmpmmpmmp")) (.terminal "rpmmpmmpmp")) (.terminal "rpmmpmmpp"))) (.terminal "rpmmpmp")) (
                      .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                          .sign ⟨3,6,9,by decide,by decide,by decide⟩ (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (
                                  .sign ⟨1,6,8,by decide,by decide,by decide⟩ (.terminal "rpmmppmmmm") (
                                      .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rpmmppmmmpm") (.terminal "rpmmppmmmpp"))) (.terminal "rpmmppmmp")) (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmppmpm") (.terminal "rpmmppmpp"))) (
                          .sign ⟨3,6,9,by decide,by decide,by decide⟩ (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmpppmm") (.terminal "rpmmpppmp")) (.terminal "rpmmpppp"))))) (.terminal "rpmp")) (
          .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
              .sign ⟨0,5,7,by decide,by decide,by decide⟩ (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,4,7,by decide,by decide,by decide⟩ (
                          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (.terminal "rppmmmmm") (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rppmmmmpm") (.terminal "rppmmmmpp"))) (
                          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rppmmmpmmm") (
                                      .sign ⟨3,6,9,by decide,by decide,by decide⟩ (
                                          .sign ⟨1,6,8,by decide,by decide,by decide⟩ (.terminal "rppmmmpmmpmm") (
                                              .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rppmmmpmmpmpm") (.terminal "rppmmmpmmpmpp"))) (.terminal "rppmmmpmmpp"))) (
                                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                      .sign ⟨3,6,9,by decide,by decide,by decide⟩ (
                                          .sign ⟨1,6,8,by decide,by decide,by decide⟩ (.terminal "rppmmmpmpmmm") (
                                              .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rppmmmpmpmmpm") (
                                                  .coord 8 (1023537/2000000) (.terminal "rppmmmpmpmmppL") (.terminal "rppmmmpmpmmppH")))) (.terminal "rppmmmpmpmp")) (.terminal "rppmmmpmpp"))) (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rppmmmppmm") (
                                      .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
                                          .sign ⟨3,6,9,by decide,by decide,by decide⟩ (
                                              .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rppmmmppmpmmm") (.terminal "rppmmmppmpmmp")) (.terminal "rppmmmppmpmp")) (.terminal "rppmmmppmpp"))) (.terminal "rppmmmppp")))) (.terminal "rppmmp")) (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                          .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,6,9,by decide,by decide,by decide⟩ (.terminal "rppmpmmmm") (.terminal "rppmpmmmp")) (
                              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (.terminal "rppmpmmpm") (.terminal "rppmpmmpp"))) (.terminal "rppmpmp")) (.terminal "rppmpp"))) (.terminal "rppp")))

def closedLeaves : List String :=
  ["rm","rpmp","rppp","rppmmp","rppmpp"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_FS.Catalogue
