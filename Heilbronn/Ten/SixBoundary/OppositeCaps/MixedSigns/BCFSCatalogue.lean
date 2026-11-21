module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCFSRpmppp

/-! The printed case splits for the BC/FS crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Catalogue

open Cover SignTrace
open TwoLowerSide (physical vertices)
open Nine.SixBoundaryTwoSideUpper (octagonXY)

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def tree : CaseTree :=
  .sign ⟨4,1,7,by decide,by decide,by decide⟩ (
      .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
          .sign ⟨0,5,7,by decide,by decide,by decide⟩ (
              .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rmmmmm") (.terminal "rmmmmp")) (
                  .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                      .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rmmmpmm") (
                          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmmmpmpmm") (
                                  .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmmmpmpmpm") (.terminal "rmmmpmpmpp"))) (.terminal "rmmmpmpp"))) (
                      .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                          .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rmmmppmm") (
                              .sign ⟨2,6,8,by decide,by decide,by decide⟩ (.terminal "rmmmppmpm") (.terminal "rmmmppmpp"))) (
                          .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmmmpppmm") (
                                  .sign ⟨4,7,9,by decide,by decide,by decide⟩ (
                                      .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rmmmpppmpmm") (
                                          .coord 8 (961057/2000000) (.terminal "rmmmpppmpmpL") (.terminal "rmmmpppmpmpH"))) (.terminal "rmmmpppmpp"))) (.terminal "rmmmpppp"))))) (
              .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rmmpmm") (.terminal "rmmpmp")) (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                          .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmmppmmmm") (.terminal "rmmppmmmp")) (
                              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmmppmmpmm") (
                                      .sign ⟨4,7,9,by decide,by decide,by decide⟩ (
                                          .sign ⟨7,8,9,by decide,by decide,by decide⟩ (
                                              .coord 3 (338882887/502000000) (.terminal "rmmppmmpmpmmL") (.terminal "rmmppmmpmpmmH")) (.terminal "rmmppmmpmpmp")) (.terminal "rmmppmmpmpp"))) (.terminal "rmmppmmpp"))) (
                          .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                              .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
                                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmmppmpmmm") (.terminal "rmmppmpmmp")) (.terminal "rmmppmpmp")) (
                              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmmppmppmm") (
                                      .sign ⟨4,7,9,by decide,by decide,by decide⟩ (
                                          .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rmmppmppmpmm") (
                                              .coord 11 (2118143/5500000) (.terminal "rmmppmppmpmpL") (.terminal "rmmppmppmpmpH"))) (.terminal "rmmppmppmpp"))) (.terminal "rmmppmppp")))) (
                      .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmmpppmm") (
                              .sign ⟨4,7,9,by decide,by decide,by decide⟩ (.terminal "rmmpppmpm") (.terminal "rmmpppmpp"))) (
                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rmmppppm") (.terminal "rmmppppp")))))) (.terminal "rmp")) (
      .sign ⟨0,5,6,by decide,by decide,by decide⟩ (
          .sign ⟨0,5,7,by decide,by decide,by decide⟩ (
              .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
                  .sign ⟨0,4,7,by decide,by decide,by decide⟩ (.terminal "rpmmmm") (.terminal "rpmmmp")) (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,4,7,by decide,by decide,by decide⟩ (
                          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (.terminal "rpmmpmmm") (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmpmmpmm") (.terminal "rpmmpmmpmp")) (.terminal "rpmmpmmpp"))) (
                          .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmpmpmmm") (.terminal "rpmmpmpmmp")) (
                                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                      .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmpmpmpmm") (
                                          .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                              .sign ⟨7,8,9,by decide,by decide,by decide⟩ (
                                                  .coord 3 (172584089/251000000) (.terminal "rpmmpmpmpmpmmL") (.terminal "rpmmpmpmpmpmmH")) (.terminal "rpmmpmpmpmpmp")) (.terminal "rpmmpmpmpmpp"))) (.terminal "rpmmpmpmpp"))) (
                              .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨2,5,7,by decide,by decide,by decide⟩ (.terminal "rpmmpmppmm") (
                                      .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
                                          .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmpmppmpmm") (
                                              .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                                  .sign ⟨7,8,9,by decide,by decide,by decide⟩ (
                                                      .coord 8 (490723/1000000) (.terminal "rpmmpmppmpmpmmL") (.terminal "rpmmpmppmpmpmmH")) (
                                                      .coord 8 (243489/500000) (.terminal "rpmmpmppmpmpmpL") (.terminal "rpmmpmppmpmpmpH"))) (.terminal "rpmmpmppmpmpp"))) (.terminal "rpmmpmppmpp"))) (
                                  .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                      .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpmmpmpppmm") (
                                          .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                              .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rpmmpmpppmpmm") (
                                                  .coord 3 (1293329/2000000) (.terminal "rpmmpmpppmpmpL") (.terminal "rpmmpmpppmpmpH"))) (.terminal "rpmmpmpppmpp"))) (.terminal "rpmmpmpppp"))))) (.terminal "rpmmpp"))) (
              .sign ⟨0,3,6,by decide,by decide,by decide⟩ (
                  .sign ⟨2,4,6,by decide,by decide,by decide⟩ (.terminal "rpmpmm") (.terminal "rpmpmp")) (
                  .sign ⟨0,4,6,by decide,by decide,by decide⟩ (
                      .sign ⟨0,6,8,by decide,by decide,by decide⟩ (
                          .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                              .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpmppmmmm") (
                                  .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                      .sign ⟨7,8,9,by decide,by decide,by decide⟩ (
                                          .coord 12 (64385513/251000000) (
                                              .coord 0 (126531353/502000000) (.terminal "rpmppmmmpmmLL") (.terminal "rpmppmmmpmmLH")) (.terminal "rpmppmmmpmmH")) (.terminal "rpmppmmmpmp")) (.terminal "rpmppmmmpp"))) (
                              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpmppmmpmm") (
                                      .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                          .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rpmppmmpmpmm") (.terminal "rpmppmmpmpmp")) (.terminal "rpmppmmpmpp"))) (.terminal "rpmppmmpp"))) (
                          .sign ⟨2,4,6,by decide,by decide,by decide⟩ (
                              .sign ⟨2,6,8,by decide,by decide,by decide⟩ (
                                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpmppmpmmm") (
                                      .sign ⟨1,7,8,by decide,by decide,by decide⟩ (
                                          .sign ⟨7,8,9,by decide,by decide,by decide⟩ (.terminal "rpmppmpmmpmm") (.terminal "rpmppmpmmpmp")) (.terminal "rpmppmpmmpp"))) (.terminal "rpmppmpmp")) (
                              .sign ⟨2,5,6,by decide,by decide,by decide⟩ (
                                  .sign ⟨3,7,9,by decide,by decide,by decide⟩ (.terminal "rpmppmppmm") (.terminal "rpmppmppmp")) (.terminal "rpmppmppp")))) (.terminal "rpmppp")))) (.terminal "rpp"))

def closedLeaves : List String :=
  ["rmp","rpp","rpmmpp","rpmppp"]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X
local notation "z" => physical a h b c e f X

theorem reaches_residual (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 5)
    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by
  refine tree.reaches_residual p.toPlacement closedLeaves ?_
  intro r hr he hpath
  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with hn | hn | hn | hn
  · exact rmp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rmp") (test := (4,1,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rmp") (test := (0,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact rpp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpp") (test := (0,5,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact rpmmpp_excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (0,5,7)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmmpp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel))
  · exact Rpmppp.excluded p hc
      (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (4,1,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (0,5,6)) (sg := false) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (0,5,7)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (0,3,6)) (sg := true) hr hn hpath.1 (by decide +kernel)) (CaseTree.route_sign (t := tree) (name := "rpmppp") (test := (0,4,6)) (sg := true) hr hn hpath.1 (by decide +kernel))

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_FS.Catalogue
