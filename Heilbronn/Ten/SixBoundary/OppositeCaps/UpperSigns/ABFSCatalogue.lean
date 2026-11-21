module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABFSGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABFSRppmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABFSRppmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABFSRpmmmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABFSRpmmmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABFSRpmmpm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABFSRpmmpp

/-! The printed case splits for the AB/FS crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_FS.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨4,1,6,by decide,by decide,by decide⟩ (.terminal "rm") (
      .sign ⟨4,1,7,by decide,by decide,by decide⟩ (
          .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
              .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                  .sign ⟨0,6,8,by decide,by decide,by decide⟩ (.terminal "rpmmmm") (.terminal "rpmmmp")) (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (.terminal "rpmmpm") (.terminal "rpmmpp"))) (.terminal "rpmp")) (
          .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
              .sign ⟨0,4,6,by decide,by decide,by decide⟩ (.terminal "rppmm") (.terminal "rppmp")) (.terminal "rppp")))

def closedLeaves : List String :=
  ["rm","rpmp","rppp","rppmp","rppmm","rpmmmp","rpmmmm","rpmmpm","rpmmpp"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with hn | hn | hn | hn | hn | hn | hn | hn | hn
  · exact rm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rm") (test := (4,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact rpmp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmp") (test := (0,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact rppp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppp") (test := (0,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmm") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmm") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rpmmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmmp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rpmmmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rpmmpm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rpmmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (2,6,9)) (sg := true) hr hn hpath.1 (by decide +kernel))

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 5) : False := by
  obtain ⟨r,hr,_⟩ := reaches_residual p hc
  have h : (tree.residual closedLeaves).length = 0 := by decide +kernel
  have he := List.length_eq_zero_iff.mp h
  simp only [he,List.not_mem_nil] at hr

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_FS.Catalogue
