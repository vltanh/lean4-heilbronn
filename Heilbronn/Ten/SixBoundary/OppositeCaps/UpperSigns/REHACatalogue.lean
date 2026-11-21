module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHAGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHARmpp
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHARmpmmp

/-! The printed case splits for the RE/HA crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
      .sign ⟨0,5,7,by decide,by decide,by decide⟩ (
          .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
              .sign ⟨0,4,7,by decide,by decide,by decide⟩ (
                  .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rmmmmm") (.terminal "rmmmmp")) (
                  .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨2,5,7,by decide,by decide,by decide⟩ (
                          .sign ⟨3,5,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (
                                  .sign ⟨5,6,8,by decide,by decide,by decide⟩ (.terminal "rmmmpmmmmm") (.terminal "rmmmpmmmmp")) (.terminal "rmmmpmmmp")) (.terminal "rmmmpmmp")) (
                          .sign ⟨2,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rmmmpmpmm") (.terminal "rmmmpmpmp")) (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (
                                      .sign ⟨5,6,8,by decide,by decide,by decide⟩ (.terminal "rmmmpmppmmm") (.terminal "rmmmpmppmmp")) (.terminal "rmmmpmppmp")) (.terminal "rmmmpmppp")))) (
                      .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                          .sign ⟨2,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨5,6,8,by decide,by decide,by decide⟩ (.terminal "rmmmppmmmm") (
                                      .sign ⟨1,6,8,by decide,by decide,by decide⟩ (.terminal "rmmmppmmmpm") (.terminal "rmmmppmmmpp"))) (.terminal "rmmmppmmp")) (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (
                                      .sign ⟨5,6,8,by decide,by decide,by decide⟩ (.terminal "rmmmppmpmmm") (
                                          .sign ⟨1,6,8,by decide,by decide,by decide⟩ (.terminal "rmmmppmpmmpm") (.terminal "rmmmppmpmmpp"))) (.terminal "rmmmppmpmp")) (
                                  .sign ⟨3,6,9,by decide,by decide,by decide⟩ (.terminal "rmmmppmppm") (
                                      .sign ⟨3,7,9,by decide,by decide,by decide⟩ (
                                          .sign ⟨1,6,8,by decide,by decide,by decide⟩ (
                                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rmmmppmpppmmm") (
                                                  .sign ⟨6,8,9,by decide,by decide,by decide⟩ (.terminal "rmmmppmpppmmpm") (
                                                      .coord 7 (1026577/2000000) (.terminal "rmmmppmpppmmppL") (.terminal "rmmmppmpppmmppH")))) (.terminal "rmmmppmpppmp")) (.terminal "rmmmppmpppp"))))) (.terminal "rmmmppp")))) (.terminal "rmmp")) (
          .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
              .sign ⟨0,7,9,by decide,by decide,by decide⟩ (
                  .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rmpmmm") (.terminal "rmpmmp")) (
                  .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨2,7,9,by decide,by decide,by decide⟩ (
                          .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rmpmpmmm") (.terminal "rmpmpmmp")) (
                          .sign ⟨3,5,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmpmpmpmm") (.terminal "rmpmpmpmp")) (
                              .sign ⟨3,6,9,by decide,by decide,by decide⟩ (.terminal "rmpmpmppm") (.terminal "rmpmpmppp")))) (
                      .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                          .sign ⟨2,7,9,by decide,by decide,by decide⟩ (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨5,6,8,by decide,by decide,by decide⟩ (.terminal "rmpmppmmmm") (.terminal "rmpmppmmmp")) (
                                  .sign ⟨1,6,8,by decide,by decide,by decide⟩ (.terminal "rmpmppmmpm") (.terminal "rmpmppmmpp"))) (
                              .sign ⟨3,5,6,by decide,by decide,by decide⟩ (.terminal "rmpmppmpm") (
                                  .sign ⟨3,6,9,by decide,by decide,by decide⟩ (.terminal "rmpmppmppm") (
                                      .sign ⟨3,7,9,by decide,by decide,by decide⟩ (
                                          .sign ⟨1,6,8,by decide,by decide,by decide⟩ (
                                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (.terminal "rmpmppmpppmmm") (.terminal "rmpmppmpppmmp")) (.terminal "rmpmppmpppmp")) (.terminal "rmpmppmpppp"))))) (.terminal "rmpmppp")))) (.terminal "rmpp"))) (.terminal "rp")

def closedLeaves : List String :=
  ["rp","rmmp","rmpp","rmpmmp"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with hn | hn | hn | hn
  · exact rp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rp") (test := (0,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact rmmp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmmp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmp") (test := (0,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmmp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpp") (test := (0,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rmpmmp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (0,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (0,4,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (0,7,9)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmpmmp") (test := (2,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel))

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Catalogue
