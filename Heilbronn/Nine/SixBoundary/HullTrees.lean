module

public import Heilbronn.Nine.SixBoundary.HullModel
public import Heilbronn.Common.DataReader
public import Heilbronn.Nine.SixBoundary.HullTrees.Part0
public import Heilbronn.Nine.SixBoundary.HullTrees.Part1
public import Heilbronn.Nine.SixBoundary.HullTrees.Part2
public import Heilbronn.Nine.SixBoundary.HullTrees.Part3
public import Heilbronn.Nine.SixBoundary.HullTrees.Part4
public import Heilbronn.Nine.SixBoundary.HullTrees.Part5
public import Heilbronn.Nine.SixBoundary.HullTrees.Part6
public import Heilbronn.Nine.SixBoundary.HullTrees.Part7
public import Heilbronn.Nine.SixBoundary.HullTrees.Part8
public import Heilbronn.Nine.SixBoundary.HullTrees.Part9
public import Heilbronn.Nine.SixBoundary.HullTrees.Part10
public import Heilbronn.Nine.SixBoundary.HullTrees.Part11
public import Heilbronn.Nine.SixBoundary.HullTrees.Part12

public import Heilbronn.Nine.SixBoundary.HullTrees.Remainder0
public import Heilbronn.Nine.SixBoundary.HullTrees.Remainder1
public import Heilbronn.Nine.SixBoundary.HullTrees.Remainder2
public import Heilbronn.Nine.SixBoundary.HullTrees.Remainder3
public import Heilbronn.Nine.SixBoundary.HullTrees.Remainder4
public import Heilbronn.Nine.SixBoundary.HullTrees.Remainder5
public import Heilbronn.Nine.SixBoundary.HullTrees.Remainder6
public import Heilbronn.Nine.SixBoundary.HullTrees.Remainder7
public import Heilbronn.Nine.SixBoundary.HullTrees.Remainder8
public import Heilbronn.Nine.SixBoundary.HullTrees.Remainder9
public import Heilbronn.Nine.SixBoundary.HullTrees.Remainder10
public import Heilbronn.Nine.SixBoundary.HullTrees.Remainder11

/-! # Exact-hull cover

The cover `root` of `Heilbronn.Nine.SixBoundary.HullModel` (35869 certificate terms in 1209 leaves):
the splits above the parts, checked here by `tree_decide`, which takes each part from the theorem of
its module. All remaining certificate subtrees are in the `Remainder` modules too; this module
only assembles their checks. -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryHull.Trees

open Cert Cert.Expr Cover Model

/-- The cover of the exact-hull case. -/
noncomputable def root : Cover.Tree Split :=
  .node (.vertex 6 5) [
    .node (.vertex 6 2) [
      .node (.vertex 6 0) [
        .node (.vertex 6 1) [
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            .node (.vertex 7 2) [part_0_0_0_0_0_0_0_0, part_0_0_0_0_0_0_0_1],
            remainder_2_0]]]],
        .node (.vertex 6 1) [
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            .node (.vertex 7 2) [part_0_0_1_0_0_0_0_0, part_0_0_1_0_0_0_0_1],
            remainder_6_0]]]],
        .node (.vertex 6 1) [
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            .node (.vertex 7 2) [part_0_0_2_0_0_0_0_0, part_0_0_2_0_0_0_0_1],
            remainder_3_0]]]]]],
    .node (.vertex 6 2) [
      .node (.vertex 6 0) [
        .node (.vertex 6 1) [
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            .node (.vertex 7 2) [part_1_0_0_0_0_0_0_0, .node (.vertex 7 0) [part_1_0_0_0_0_0_0_1_0, part_1_0_0_0_0_0_0_1_1, part_1_0_0_0_0_0_0_1_2]],
            remainder_4_0]]],
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            .node (.vertex 7 2) [
            remainder_0_0,
            part_1_0_0_1_0_0_0_1],
            remainder_8_0]]],
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            .node (.vertex 7 2) [
            part_1_0_0_2_0_0_0_0,
            .node (.vertex 7 0) [
            part_1_0_0_2_0_0_0_1_0,
            part_1_0_0_2_0_0_0_1_1,
            remainder_11_0]],
            remainder_5_0]]]],
        .node (.vertex 6 1) [
          .node (.vertex 6 3) [],
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            .node (.vertex 7 2) [part_1_0_1_1_0_0_0_0, part_1_0_1_1_0_0_0_1],
            remainder_10_0]]],
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            .node (.vertex 7 2) [
            remainder_1_0,
            part_1_0_1_2_0_0_0_1],
            remainder_9_0]]]],
        .node (.vertex 6 1) [
          .node (.vertex 6 3) [],
          .node (.vertex 6 3) [.node (.vertex 6 4) []],
          .node (.vertex 6 3) [
            .node (.vertex 6 4) [
            .node (.vertex 7 5) [
            .node (.vertex 7 2) [
            part_1_0_2_2_0_0_0_0,
            .node (.vertex 7 0) [
            part_1_0_2_2_0_0_0_1_0,
            part_1_0_2_2_0_0_0_1_1,
            remainder_2_1]],
            remainder_7_0]]]]]]]

theorem root_ok : checkTree spec [] root = true := by
  tree_decide 150 4 using part_0_0_0_0_0_0_0_0_ok, part_0_0_0_0_0_0_0_1_ok, part_0_0_1_0_0_0_0_0_ok, part_0_0_1_0_0_0_0_1_ok, part_0_0_2_0_0_0_0_0_ok, part_0_0_2_0_0_0_0_1_ok, part_1_0_0_0_0_0_0_0_ok, part_1_0_0_0_0_0_0_1_0_ok,
    part_1_0_0_0_0_0_0_1_1_ok, part_1_0_0_0_0_0_0_1_2_ok, part_1_0_0_1_0_0_0_1_ok, part_1_0_0_2_0_0_0_0_ok, part_1_0_0_2_0_0_0_1_0_ok, part_1_0_0_2_0_0_0_1_1_ok, part_1_0_1_1_0_0_0_0_ok, part_1_0_1_1_0_0_0_1_ok, part_1_0_1_2_0_0_0_1_ok,
    part_1_0_2_2_0_0_0_0_ok, part_1_0_2_2_0_0_0_1_0_ok, part_1_0_2_2_0_0_0_1_1_ok,
    remainder_2_0_ok, remainder_6_0_ok, remainder_3_0_ok, remainder_4_0_ok, remainder_0_0_ok, remainder_8_0_ok, remainder_11_0_ok, remainder_5_0_ok, remainder_10_0_ok, remainder_1_0_ok, remainder_9_0_ok, remainder_2_1_ok, remainder_7_0_ok

end Heilbronn.Nine.SixBoundaryHull.Trees
