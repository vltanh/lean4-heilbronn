module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRpppp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRpppm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRpmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRpmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmpppm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmpmmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmpmpm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmpmpp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmppmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmpppp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRppmmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRppmpm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRppmpp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmpmmmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmppmmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRppmmmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmppmmpp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRppmmmmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmpmmmmpm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmpmmmmpp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmppmmpmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmppmmpmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRppmmmmmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRppmmmmmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABFSRmpmmmmm

/-! The printed case splits for the AB/FS crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨4,1,7,by decide,by decide,by decide⟩ (
      .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
          .sign ⟨2,1,6,by decide,by decide,by decide⟩ (.terminal "rmmm") (.terminal "rmmp")) (
          .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
              .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                      .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmmmmm") (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmmmmpm") (.terminal "rmpmmmmpp"))) (.terminal "rmpmmmp")) (.terminal "rmpmmp")) (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (.terminal "rmpmpm") (.terminal "rmpmpp"))) (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                      .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmppmmm") (
                          .sign ⟨4,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rmppmmpmm") (.terminal "rmppmmpmp")) (.terminal "rmppmmpp"))) (.terminal "rmppmp")) (
                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmpppm") (.terminal "rmpppp"))))) (
      .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
          .sign ⟨2,1,6,by decide,by decide,by decide⟩ (.terminal "rpmm") (.terminal "rpmp")) (
          .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
              .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                      .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rppmmmmmm") (.terminal "rppmmmmmp")) (.terminal "rppmmmmp")) (.terminal "rppmmmp")) (.terminal "rppmmp")) (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (.terminal "rppmpm") (.terminal "rppmpp"))) (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (.terminal "rpppm") (.terminal "rpppp"))))

def closedLeaves : List String :=
  ["rpppp","rpppm","rmmm","rmmp","rpmm","rpmp","rmpppm","rmpmmp","rmpmpm","rmpmpp","rmppmp","rmpppp","rppmmp","rppmpm","rppmpp","rmpmmmp","rmppmmm","rppmmmp","rmppmmpp","rppmmmmp","rmpmmmmpm","rmpmmmmpp","rmppmmpmm","rmppmmpmp","rppmmmmmm","rppmmmmmp","rmpmmmmm"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · exact Rpppp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpppp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpppp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpppp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpppp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rpppm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpppm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpppm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpppm") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpppm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rmmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmmm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmm") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmp") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rpmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmm") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rpmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmp") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpppm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (3,7,9)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rmpmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpmpm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmpm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rmpmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmppmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (2,6,9)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpppp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (3,7,9)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppmpm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmpm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rppmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpmmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmmmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmp") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmp") (test := (2,6,9)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmppmmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmppmmm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmm") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmm") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmm") (test := (3,7,9)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rppmmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmmmp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmp") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmp") (test := (2,6,9)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmppmmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmppmmpp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpp") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpp") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpp") (test := (3,7,9)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpp") (test := (4,7,9)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppmmmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmmmmp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmp") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmp") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmp") (test := (3,7,9)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpmmmmpm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmmmmpm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmpm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmpm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmpm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmpm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmpm") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmpm") (test := (3,7,9)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmpm") (test := (4,7,9)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rmpmmmmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmmmmpp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmpp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmpp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmpp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmpp") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmpp") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmpp") (test := (3,7,9)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmpp") (test := (4,7,9)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmppmmpmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmppmmpmm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpmm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpmm") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpmm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpmm") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpmm") (test := (3,7,9)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpmm") (test := (4,7,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpmm") (test := (7,8,9)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rmppmmpmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmppmmpmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpmp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpmp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpmp") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpmp") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpmp") (test := (3,7,9)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpmp") (test := (4,7,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmmpmp") (test := (7,8,9)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppmmmmmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmmmmmm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmmm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmmm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmmm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmmm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmmm") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmmm") (test := (3,7,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmmm") (test := (1,7,8)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rppmmmmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmmmmmp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmmp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmmp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmmp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmmp") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmmp") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmmp") (test := (3,7,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmmmmp") (test := (1,7,8)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpmmmmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmmmmm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmm") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmmmm") (test := (3,7,9)) (sg := false) hr hn hpath.1 (by decide +kernel))

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5) : False := by
  obtain ⟨r,hr,_⟩ := reaches_residual p hc
  have h : (tree.residual closedLeaves).length = 0 := by decide +kernel
  have he := List.length_eq_zero_iff.mp h
  simp only [he,List.not_mem_nil] at hr

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_FS.Catalogue
