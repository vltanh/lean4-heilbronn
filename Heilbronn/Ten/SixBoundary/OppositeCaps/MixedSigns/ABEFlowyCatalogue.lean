module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyRmmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyRpmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyRmpppp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyRpmmmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyRpmmpm

/-! The printed case splits for the AB/EF crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.Cataloguelowy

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
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmpmmmm") (.terminal "rmpmmmp")) (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmpmmpm") (
                          .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmmppm") (.terminal "rmpmmppp")))) (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmpmpm") (.terminal "rmpmpp"))) (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                          .sign ⟨4,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rmppmmmmm") (.terminal "rmppmmmmp")) (.terminal "rmppmmmp")) (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmppmmpm") (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmppmmppm") (.terminal "rmppmmppp")))) (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                          .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmppmpmm") (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rmppmpmpm") (.terminal "rmppmpmpp"))) (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmppmppm") (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmppmpppm") (.terminal "rmppmpppp"))))) (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmpppm") (.terminal "rmpppp"))))) (
      .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
          .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
              .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmmm") (.terminal "rpmmmp")) (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmpm") (.terminal "rpmmpp"))) (.terminal "rpmp")) (
          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rppmmmm") (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rppmmmpm") (
                              .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rppmmmppm") (.terminal "rppmmmppp")))) (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rppmmpm") (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rppmmppm") (
                              .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rppmmpppm") (.terminal "rppmmpppp"))))) (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rppmpm") (.terminal "rppmpp"))) (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpppmmm") (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpppmmpm") (
                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rpppmmppm") (.terminal "rpppmmppp")))) (
                      .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                          .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rpppmpmm") (
                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rpppmpmpm") (.terminal "rpppmpmpp"))) (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpppmppm") (
                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                  .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rpppmpppmm") (.terminal "rpppmpppmp")) (.terminal "rpppmpppp"))))) (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rppppm") (.terminal "rppppp")))))

def closedLeaves : List String :=
  ["rmmp","rpmp","rmpppp","rpmmmm","rpmmpm"]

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
  rcases he with hn | hn | hn | hn | hn
  · exact RegionLowy.Rmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmp") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact RegionLowy.Rpmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmp") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact RegionLowy.Rmpppp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact RegionLowy.Rpmmmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact RegionLowy.Rpmmpm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (2,6,9)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel))

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.Cataloguelowy
