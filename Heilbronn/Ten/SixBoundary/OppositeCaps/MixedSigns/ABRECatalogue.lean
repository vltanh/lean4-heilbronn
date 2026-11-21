module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABREGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRERmpmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRERpmpmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRERpppmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRERmpmmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRERmppp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRERpmppp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRERppppp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRERmpmmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRERmppmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRERmppmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRERpmpmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRERpmppm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRERpppmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABRERppppm

/-! The printed case splits for the AB/RE crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
      .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rmm") (
          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
              .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                  .sign ⟨5,7,8,by decide,by decide,by decide⟩ (.terminal "rmpmmm") (.terminal "rmpmmp")) (.terminal "rmpmp")) (
              .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,6,9,by decide,by decide,by decide⟩ (.terminal "rmppmm") (.terminal "rmppmp")) (.terminal "rmppp")))) (
      .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
          .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rpmm") (
              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpmpmm") (.terminal "rpmpmp")) (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (.terminal "rpmppm") (.terminal "rpmppp")))) (
          .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rppm") (
              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpppmm") (.terminal "rpppmp")) (
                  .sign ⟨2,1,6,by decide,by decide,by decide⟩ (.terminal "rppppm") (.terminal "rppppp")))))

def closedLeaves : List String :=
  ["rmm","rpmm","rppm","rmpmp","rpmpmp","rpppmp","rmpmmm","rmppp","rpmppp","rppppp","rmpmmp","rmppmm","rmppmp","rpmpmm","rpmppm","rpppmm","rppppm"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · exact rmm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmm") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmm") (test := (2,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact rpmm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmm") (test := (2,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact rppm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppm") (test := (2,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rmpmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmp") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmp") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmp") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rpmpmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmpmp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmp") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmp") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rpppmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpppmp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpppmp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpppmp") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpppmp") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpppmp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpmmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmmm") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmm") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmm") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmm") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmm") (test := (5,7,8)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rmppp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmppp") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppp") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppp") (test := (2,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rpmppp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (2,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppppp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppppp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppppp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppppp") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppppp") (test := (2,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppppp") (test := (2,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (5,7,8)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmppmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmppmm") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmm") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmm") (test := (2,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmm") (test := (2,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rmppmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (0,3,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (2,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmppmp") (test := (2,6,9)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rpmpmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rpmppm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmppm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppm") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppm") (test := (2,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rpppmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpppmm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpppmm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpppmm") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpppmm") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpppmm") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rppppm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppppm") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppppm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppppm") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppppm") (test := (2,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppppm") (test := (2,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel))

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3) : False := by
  obtain ⟨r,hr,_⟩ := reaches_residual p hc
  have h : (tree.residual closedLeaves).length = 0 := by decide +kernel
  have he := List.length_eq_zero_iff.mp h
  simp only [he,List.not_mem_nil] at hr

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE.Catalogue
