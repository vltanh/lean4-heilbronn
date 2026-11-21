module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHAGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHARmmm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHARpp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHARmpm
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHARpmmmp

/-! The printed case splits for the HA/CR crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
      .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
          .sign ⟨0,7,8,by decide,by decide,by decide⟩ (.terminal "rmmm") (
              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rmmpm") (
                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (.terminal "rmmppm") (
                      .sign ⟨2,6,9,by decide,by decide,by decide⟩ (.terminal "rmmpppm") (
                          .sign ⟨2,7,8,by decide,by decide,by decide⟩ (.terminal "rmmppppm") (.terminal "rmmppppp")))))) (
          .sign ⟨0,7,8,by decide,by decide,by decide⟩ (.terminal "rmpm") (
              .sign ⟨2,4,7,by decide,by decide,by decide⟩ (
                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (.terminal "rmppmm") (
                      .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                          .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                              .sign ⟨2,7,8,by decide,by decide,by decide⟩ (.terminal "rmppmpmmm") (.terminal "rmppmpmmp")) (
                              .sign ⟨2,7,8,by decide,by decide,by decide⟩ (.terminal "rmppmpmpm") (.terminal "rmppmpmpp"))) (
                          .sign ⟨2,7,8,by decide,by decide,by decide⟩ (.terminal "rmppmppm") (.terminal "rmppmppp")))) (
                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (.terminal "rmpppm") (
                      .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                          .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                              .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmppppmmm") (.terminal "rmppppmmp")) (.terminal "rmppppmp")) (
                          .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rmpppppm") (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmppppppm") (.terminal "rmppppppp")))))))) (
      .sign ⟨0,4,7,by decide,by decide,by decide⟩ (
          .sign ⟨0,6,9,by decide,by decide,by decide⟩ (
              .sign ⟨0,7,8,by decide,by decide,by decide⟩ (
                  .sign ⟨2,4,7,by decide,by decide,by decide⟩ (.terminal "rpmmmm") (.terminal "rpmmmp")) (
                  .sign ⟨2,4,7,by decide,by decide,by decide⟩ (.terminal "rpmmpm") (.terminal "rpmmpp"))) (
              .sign ⟨0,7,8,by decide,by decide,by decide⟩ (
                  .sign ⟨2,4,7,by decide,by decide,by decide⟩ (
                      .sign ⟨2,6,9,by decide,by decide,by decide⟩ (.terminal "rpmpmmm") (.terminal "rpmpmmp")) (.terminal "rpmpmp")) (
                  .sign ⟨2,4,7,by decide,by decide,by decide⟩ (
                      .sign ⟨2,1,6,by decide,by decide,by decide⟩ (
                          .sign ⟨2,6,9,by decide,by decide,by decide⟩ (
                              .sign ⟨2,7,8,by decide,by decide,by decide⟩ (.terminal "rpmppmmmm") (.terminal "rpmppmmmp")) (
                              .sign ⟨2,7,8,by decide,by decide,by decide⟩ (.terminal "rpmppmmpm") (.terminal "rpmppmmpp"))) (
                          .sign ⟨2,7,8,by decide,by decide,by decide⟩ (
                              .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpmppmpmm") (.terminal "rpmppmpmp")) (.terminal "rpmppmpp"))) (
                      .sign ⟨2,5,7,by decide,by decide,by decide⟩ (
                          .sign ⟨2,1,6,by decide,by decide,by decide⟩ (.terminal "rpmpppmm") (
                              .sign ⟨3,5,7,by decide,by decide,by decide⟩ (.terminal "rpmpppmpm") (.terminal "rpmpppmpp"))) (
                          .sign ⟨2,1,6,by decide,by decide,by decide⟩ (.terminal "rpmppppm") (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpmpppppm") (.terminal "rpmpppppp"))))))) (.terminal "rpp"))

def closedLeaves : List String :=
  ["rmmpm","rmpppm","rmmm","rpp","rmpm","rpmmmp"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with hn | hn | hn | hn | hn | hn
  · exact rmmpm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmmpm") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmpm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmpm") (test := (0,7,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmpm") (test := (2,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact rmpppm_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (0,7,8)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (2,4,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpppm") (test := (2,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rmmm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmmm") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmm") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmm") (test := (0,7,8)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpp") (test := (0,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpp") (test := (0,4,7)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpm.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpm") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpm") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpm") (test := (0,7,8)) (sg := false) hr hn hpath.1 (by decide +kernel))
  · exact Rpmmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmmp") (test := (0,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmp") (test := (0,4,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmp") (test := (0,6,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmp") (test := (0,7,8)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmmp") (test := (2,4,7)) (sg := true) hr hn hpath.1 (by decide +kernel))

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Catalogue
