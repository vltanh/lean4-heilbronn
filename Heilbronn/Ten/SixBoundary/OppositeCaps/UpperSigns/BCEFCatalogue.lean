module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRpmmpp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRppmmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRpmmpm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRpmpmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRpmppp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRppmmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRppmpmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRppmpmpp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRppmppmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRppmpppm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRppmpmpmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRppmpmpmp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRppmppmpm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRppmppmpp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRppmppppm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BCEFRppmppppp

/-! The printed case splits for the BC/EF crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨4,1,6,by decide,by decide,by decide⟩ (.terminal "rm") (
      .sign ⟨4,1,7,by decide,by decide,by decide⟩ (
          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rpmmm") (
                  .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmpm") (.terminal "rpmmpp"))) (
              .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
                  .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rpmpmm") (.terminal "rpmpmp")) (
                  .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rpmppm") (.terminal "rpmppp")))) (
          .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
              .sign ⟨0,4,7,by decide,by decide,by decide⟩ (
                  .sign ⟨0,6,8,by decide,by decide,by decide⟩ (.terminal "rppmmm") (.terminal "rppmmp")) (
                  .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                      .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rppmpmm") (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (
                              .sign ⟨3,6,9,by decide,by decide,by decide⟩ (.terminal "rppmpmpmm") (.terminal "rppmpmpmp")) (.terminal "rppmpmpp"))) (
                      .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
                          .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rppmppmm") (
                              .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rppmppmpm") (.terminal "rppmppmpp"))) (
                          .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rppmpppm") (
                              .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rppmppppm") (.terminal "rppmppppp")))))) (.terminal "rppp")))

def closedLeaves : List String :=
  ["rm","rppp","rpmmm","rpmpmm","rpmppm","rpmmpp","rppmmm","rpmmpm","rpmpmp","rpmppp","rppmmp","rppmpmm","rppmpmpp","rppmppmm","rppmpppm","rppmpmpmm","rppmpmpmp","rppmppmpm","rppmppmpp","rppmppppm","rppmppppp"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · exact rm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rm") (test := (4,1,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact rppp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact rpmmm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmm") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmm") (test := (3,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact rpmpmm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (2,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmm") (test := (3,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact rpmppm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmppm") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppm") (test := (2,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppm") (test := (3,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rpmmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppmmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmmm") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmm") (test := (0,4,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rpmmpm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpm") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rpmpmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmpmp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmp") (test := (2,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmpmp") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rpmppp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (2,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (0,4,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmmp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppmpmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmpmm") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmm") (test := (0,4,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmm") (test := (3,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rppmpmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmpmpp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpp") (test := (0,4,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpp") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppmppmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmppmm") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmm") (test := (0,4,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmm") (test := (2,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmm") (test := (3,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rppmpppm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmpppm") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpppm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpppm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpppm") (test := (0,4,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpppm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpppm") (test := (2,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpppm") (test := (3,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rppmpmpmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmpmpmm") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpmm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpmm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpmm") (test := (0,4,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpmm") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpmm") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpmm") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpmm") (test := (3,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rppmpmpmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmpmpmp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpmp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpmp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpmp") (test := (0,4,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpmp") (test := (0,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpmp") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpmp") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmpmpmp") (test := (3,6,9)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppmppmpm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmppmpm") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmpm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmpm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmpm") (test := (0,4,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmpm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmpm") (test := (2,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmpm") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmpm") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rppmppmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmppmpp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmpp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmpp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmpp") (test := (0,4,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmpp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmpp") (test := (2,6,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmpp") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppmpp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rppmppppm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmppppm") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppppm") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppppm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppppm") (test := (0,4,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppppm") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppppm") (test := (2,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppppm") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppppm") (test := (3,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rppmppppp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rppmppppp") (test := (4,1,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppppp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppppp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppppp") (test := (0,4,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppppp") (test := (0,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppppp") (test := (2,6,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppppp") (test := (3,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rppmppppp") (test := (3,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel))

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 4) : False := by
  obtain ⟨r,hr,_⟩ := reaches_residual p hc
  have h : (tree.residual closedLeaves).length = 0 := by decide +kernel
  have he := List.length_eq_zero_iff.mp h
  simp only [he,List.not_mem_nil] at hr

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.BC_EF.Catalogue
