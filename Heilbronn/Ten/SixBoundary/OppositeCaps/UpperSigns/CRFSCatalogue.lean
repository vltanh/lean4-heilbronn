module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSRppmpp

/-! The printed case splits for the CR/FS crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Catalogue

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
                          .sign ⟨2,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rpmmmmmmm") (.terminal "rpmmmmmmp")) (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rpmmmmmpm") (.terminal "rpmmmmmpp"))) (
                          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmmmpmmm") (.terminal "rpmmmmpmmp")) (.terminal "rpmmmmpmp")) (.terminal "rpmmmmpp"))) (
                      .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                          .sign ⟨2,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨2,6,8,by decide,by decide,by decide⟩ (.terminal "rpmmmpmmm") (.terminal "rpmmmpmmp")) (
                              .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
                                  .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rpmmmpmpmm") (.terminal "rpmmmpmpmp")) (.terminal "rpmmmpmpp"))) (
                          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rpmmmppmm") (.terminal "rpmmmppmp")) (.terminal "rpmmmppp")))) (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                          .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rpmmpmmmm") (.terminal "rpmmpmmmp")) (
                              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rpmmpmmpmm") (.terminal "rpmmpmmpmp")) (.terminal "rpmmpmmpp"))) (
                          .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                              .sign ⟨2,6,8,by decide,by decide,by decide⟩ (.terminal "rpmmpmpmm") (.terminal "rpmmpmpmp")) (
                              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (.terminal "rpmmpmppm") (.terminal "rpmmpmppp")))) (
                      .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                          .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rpmmppmm") (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmppmpm") (.terminal "rpmmppmpp"))) (.terminal "rpmmppp")))) (.terminal "rpmp")) (
          .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
              .sign ⟨0,5,7,by decide,by decide,by decide⟩ (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,4,7,by decide,by decide,by decide⟩ (
                          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (.terminal "rppmmmmm") (.terminal "rppmmmmp")) (
                          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rppmmmpmmm") (
                                      .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rppmmmpmmpm") (.terminal "rppmmmpmmpp"))) (
                                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (.terminal "rppmmmpmpm") (.terminal "rppmmmpmpp"))) (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rppmmmppm") (.terminal "rppmmmppp")))) (.terminal "rppmmp")) (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                          .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rppmpmmmm") (.terminal "rppmpmmmp")) (
                              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (.terminal "rppmpmmpm") (.terminal "rppmpmmpp"))) (.terminal "rppmpmp")) (.terminal "rppmpp"))) (.terminal "rppp")))

def closedLeaves : List String :=
  ["rm","rpmp","rppp","rppmmp","rppmpp"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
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

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Catalogue
