module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowxRmpmpp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowxRmpppp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowxRpmmmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowxRpmmpm

/-! The printed case splits for the AB/EF crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.Cataloguelowx

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨4,1,7,by decide,by decide,by decide⟩ (
      .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
          .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
              .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmmmmm") (.terminal "rmmmmp")) (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmmmpm") (.terminal "rmmmpp"))) (.terminal "rmmp")) (
          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                          .sign ⟨4,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rmpmmmmmm") (.terminal "rmpmmmmmp")) (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rmpmmmmpm") (.terminal "rmpmmmmpp"))) (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmmmpm") (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmmmppm") (.terminal "rmpmmmppp")))) (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmpmmpm") (.terminal "rmpmmpp"))) (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmpmpm") (.terminal "rmpmpp"))) (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                          .sign ⟨4,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rmppmmmmm") (.terminal "rmppmmmmp")) (.terminal "rmppmmmp")) (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmppmmpm") (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmppmmppm") (.terminal "rmppmmppp")))) (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmppmpm") (.terminal "rmppmpp"))) (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmpppm") (.terminal "rmpppp"))))) (
      .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
          .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
              .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmmm") (.terminal "rpmmmp")) (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmpm") (.terminal "rpmmpp"))) (.terminal "rpmp")) (
          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                          .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rppmmmmm") (
                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rppmmmmpm") (.terminal "rppmmmmpp"))) (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rppmmmpmm") (.terminal "rppmmmpmp")) (
                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                  .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rppmmmppmm") (.terminal "rppmmmppmp")) (.terminal "rppmmmppp")))) (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                          .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rppmmpmm") (.terminal "rppmmpmp")) (
                          .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                              .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rppmmppmm") (.terminal "rppmmppmp")) (.terminal "rppmmppp")))) (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rppmpm") (.terminal "rppmpp"))) (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                          .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rpppmmmm") (
                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rpppmmmpm") (.terminal "rpppmmmpp"))) (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rpppmmpmm") (.terminal "rpppmmpmp")) (
                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rpppmmppm") (.terminal "rpppmmppp")))) (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpppmpm") (
                          .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                              .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rpppmppmm") (.terminal "rpppmppmp")) (.terminal "rpppmppp")))) (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rppppm") (.terminal "rppppp")))))

def closedLeaves : List String :=
  ["rmpmpp","rmpppp","rpmmmm","rpmmpm"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with hn | hn | hn | hn
  · exact RegionLowx.Rmpmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact RegionLowx.Rmpppp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact RegionLowx.Rpmmmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact RegionLowx.Rpmmpm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (2,6,9)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel))

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.Cataloguelowx
