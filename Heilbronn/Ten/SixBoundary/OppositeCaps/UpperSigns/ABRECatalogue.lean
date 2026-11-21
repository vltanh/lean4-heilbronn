module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABREGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRERmpppp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRERppmpp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRERmpmpp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRERppp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRERmpppm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRERmppm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRERmpmpm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.ABRERppmpm

/-! The printed case splits for the AB/RE crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_RE.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
      .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rmm") (
          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rmpmm") (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmpmpm") (.terminal "rmpmpp"))) (
              .sign ⟨2,6,9,by decide,by decide,by decide⟩ (.terminal "rmppm") (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmpppm") (.terminal "rmpppp"))))) (
      .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rpm") (
          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rppmm") (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rppmpm") (.terminal "rppmpp"))) (.terminal "rppp")))

def closedLeaves : List String :=
  ["rmm","rpm","rmpmm","rppmm","rmpppp","rppmpp","rmpmpp","rppp","rmpppm","rmppm","rmpmpm","rppmpm"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · exact rmm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmm") (test := (2,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact rpm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpm") (test := (2,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact rmpmm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmm") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmm") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmm") (test := (3,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact rppmm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmm") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmm") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmm") (test := (3,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rmpppp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (2,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (2,6,9)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppp") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppp") (test := (2,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpppm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (2,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (2,6,9)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rmppm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmppm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppm") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppm") (test := (2,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppm") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rmpmpm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmpm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpm") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpm") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpm") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmpm") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rppmpm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmpm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpm") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpm") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpm") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpm") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel))

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3) : False := by
  obtain ⟨r,hr,_⟩ := reaches_residual p hc
  have h : (tree.residual closedLeaves).length = 0 := by decide +kernel
  have he := List.length_eq_zero_iff.mp h
  simp only [he,List.not_mem_nil] at hr

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.AB_RE.Catalogue
