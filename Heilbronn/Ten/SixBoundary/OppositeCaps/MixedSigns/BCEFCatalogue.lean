module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEFGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEFRmpppp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEFRmpmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEFRmppmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEFRmmmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEFRmmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEFRpmpp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCEFRmmmmp

/-! The printed case splits for the BC/EF crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨4,1,7,by decide,by decide,by decide⟩ (
      .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
          .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
              .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                  .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmmmmm") (.terminal "rmmmmp")) (.terminal "rmmmp")) (.terminal "rmmp")) (
          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
              .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                  .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmmm") (.terminal "rmpmmp")) (.terminal "rmpmp")) (
              .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmppmm") (.terminal "rmppmp")) (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmpppm") (.terminal "rmpppp"))))) (
      .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
          .sign ⟨0,4,7,by decide,by decide,by decide⟩ (
              .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmmm") (.terminal "rpmmmp")) (.terminal "rpmmp")) (
              .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpmpmm") (.terminal "rpmpmp")) (.terminal "rpmpp"))) (
          .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
              .sign ⟨0,4,7,by decide,by decide,by decide⟩ (
                  .sign ⟨0,6,8,by decide,by decide,by decide⟩ (.terminal "rppmmm") (.terminal "rppmmp")) (
                  .sign ⟨0,6,8,by decide,by decide,by decide⟩ (.terminal "rppmpm") (
                      .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rppmppmmm") (.terminal "rppmppmmp")) (.terminal "rppmppmp")) (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rppmpppmm") (.terminal "rppmpppmp")) (.terminal "rppmpppp"))))) (.terminal "rppp")))

def closedLeaves : List String :=
  ["rppp","rmpppp","rmpmp","rmppmp","rmmmp","rmmp","rpmpp","rmmmmp"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with hn | hn | hn | hn | hn | hn | hn | hn
  · exact rppp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpppp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (2,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmppmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (2,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmmmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmp") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmp") (test := (2,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmp") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmp") (test := (2,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rpmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmpp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpp") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpp") (test := (0,4,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpp") (test := (2,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmmmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmmmmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmmp") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmmp") (test := (2,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmmp") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmmmp") (test := (4,7,9)) (sg := true) hr hn hpath.1 (by decide +kernel))

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_EF.Catalogue
