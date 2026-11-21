module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.TriangleReplay
meta import Heilbronn.Common.DataReader

/-! The printed triangular-right branch E1. -/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree.TriangleTables.E1

open Cover SignTrace

set_option maxHeartbeats 0
set_option maxRecDepth 16384

/-- The printed terminal case E1H0m. -/
def E1H0m : TriangleLeaf :=
  ⟨[.plucker ⟨1, 0, 3, 5, 7⟩ ((1, 3, 7), true),
    .plucker ⟨1, 0, 5, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 5, 7, 8⟩ ((1, 7, 8), false),
    .plucker ⟨2, 0, 1, 5, 9⟩ ((0, 2, 9), true),
    .plucker ⟨5, 0, 1, 2, 9⟩ ((1, 5, 9), false),
    .plucker ⟨6, 0, 2, 3, 7⟩ ((3, 6, 7), false),
    .plucker ⟨7, 0, 1, 3, 8⟩ ((3, 7, 8), true),
    .plucker ⟨7, 1, 2, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 1, 2, 8, 9⟩ ((7, 8, 9), true)],
   .four (0, 2, 3) ![6, 7, 8, 9] true⟩

/-- The printed terminal case E1H0p. -/
def E1H0p : TriangleLeaf :=
  ⟨[.plucker ⟨0, 1, 2, 3, 9⟩ ((0, 2, 9), true),
    .plucker ⟨0, 1, 3, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 3, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨0, 1, 3, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨1, 0, 3, 5, 7⟩ ((1, 3, 7), true),
    .plucker ⟨1, 0, 5, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 5, 7, 8⟩ ((1, 7, 8), false),
    .plucker ⟨3, 0, 1, 2, 9⟩ ((1, 3, 9), true),
    .plucker ⟨3, 0, 1, 7, 9⟩ ((3, 7, 9), false),
    .plucker ⟨3, 0, 2, 6, 9⟩ ((3, 6, 9), false),
    .plucker ⟨3, 0, 2, 8, 9⟩ ((3, 8, 9), false),
    .plucker ⟨5, 0, 1, 2, 9⟩ ((1, 5, 9), false),
    .plucker ⟨6, 0, 2, 3, 7⟩ ((3, 6, 7), false),
    .plucker ⟨6, 0, 2, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨7, 0, 1, 3, 8⟩ ((3, 7, 8), true),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 1, 8, 9⟩ ((7, 8, 9), true)],
   .polynomial .global [
    .rightHull,
    .triangle (1, 2, 5) true (.two 6 8),
    .triangle (1, 5, 7) true .none,
    .triangle (0, 3, 7) false .none,
    .affine 0,
    .affine 1,
    .affine 12,
    .affine 13,
    .affine 7,
    .quad (0, 1, 2, 7) (.one 8)]
    (term_rows% "../../../../Data/TypeII133Triangle/E1H0p.txt")⟩

/-- The printed terminal case E1H1m. -/
def E1H1m : TriangleLeaf :=
  ⟨[.plucker ⟨0, 1, 3, 7, 9⟩ ((0, 7, 9), false),
    .plucker ⟨1, 0, 3, 5, 7⟩ ((1, 3, 7), true),
    .plucker ⟨1, 0, 5, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 5, 7, 8⟩ ((1, 7, 8), false),
    .plucker ⟨2, 0, 1, 5, 9⟩ ((0, 2, 9), true),
    .plucker ⟨3, 0, 2, 6, 7⟩ ((3, 6, 7), false),
    .plucker ⟨3, 0, 2, 7, 8⟩ ((3, 7, 8), true),
    .plucker ⟨3, 0, 2, 7, 9⟩ ((3, 7, 9), true),
    .plucker ⟨5, 0, 1, 2, 9⟩ ((1, 5, 9), false),
    .plucker ⟨7, 0, 1, 2, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 2, 8, 9⟩ ((7, 8, 9), true)],
   .polynomial .global [
    .rightHull,
    .triangle (0, 1, 2) true .none,
    .triangle (0, 1, 5) true .none,
    .triangle (1, 2, 5) true (.two 6 8),
    .affine 0,
    .affine 1,
    .affine 2,
    .affine 3,
    .affine 7,
    .quad (0, 1, 2, 3) (.three 6 8 9)]
    (term_rows% "../../../../Data/TypeII133Triangle/E1H1m.txt")⟩

/-- The printed terminal case E1H1pm. -/
def E1H1pm : TriangleLeaf :=
  ⟨[.plucker ⟨0, 1, 2, 3, 9⟩ ((0, 2, 9), true),
    .plucker ⟨0, 1, 3, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 3, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨1, 0, 3, 5, 7⟩ ((1, 3, 7), true),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 5, 7, 8⟩ ((1, 7, 8), false),
    .plucker ⟨3, 0, 1, 2, 9⟩ ((1, 3, 9), true),
    .plucker ⟨3, 0, 2, 6, 7⟩ ((3, 6, 7), false),
    .plucker ⟨3, 0, 2, 6, 9⟩ ((3, 6, 9), false),
    .plucker ⟨3, 0, 2, 7, 8⟩ ((3, 7, 8), true),
    .plucker ⟨3, 0, 2, 8, 9⟩ ((3, 8, 9), false),
    .plucker ⟨5, 0, 1, 2, 9⟩ ((1, 5, 9), false),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 2, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨7, 1, 2, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 1, 2, 8, 9⟩ ((7, 8, 9), true)],
   .polynomial .e1 [
    .triangle (2, 5, 6) true .none,
    .rightHull,
    .triangle (1, 3, 6) false .none,
    .affine 10,
    .affine 6,
    .affine 7,
    .affine 8,
    .quad (0, 1, 2, 6) (.one 8)]
    (term_rows% "../../../../Data/TypeII133Triangle/E1H1pm.txt")⟩

/-- The printed terminal case E1H1ppm. -/
def E1H1ppm : TriangleLeaf :=
  ⟨[.plucker ⟨0, 1, 2, 3, 9⟩ ((0, 2, 9), true),
    .plucker ⟨0, 1, 3, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 3, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨1, 0, 3, 5, 7⟩ ((1, 3, 7), true),
    .plucker ⟨1, 0, 3, 6, 8⟩ ((1, 6, 8), false),
    .plucker ⟨1, 0, 3, 7, 8⟩ ((1, 7, 8), false),
    .plucker ⟨1, 0, 5, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨3, 0, 1, 2, 9⟩ ((1, 3, 9), true),
    .plucker ⟨3, 0, 1, 6, 7⟩ ((3, 6, 7), false),
    .plucker ⟨3, 0, 1, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 0, 1, 6, 9⟩ ((3, 6, 9), false),
    .plucker ⟨3, 0, 2, 7, 8⟩ ((3, 7, 8), true),
    .plucker ⟨3, 0, 2, 8, 9⟩ ((3, 8, 9), false),
    .plucker ⟨5, 0, 1, 2, 9⟩ ((1, 5, 9), false),
    .plucker ⟨6, 0, 2, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨7, 1, 2, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 1, 2, 8, 9⟩ ((7, 8, 9), true),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), true)],
   .polynomial .e1 [
    .triangle (2, 5, 6) true .none,
    .rightHull,
    .triangle (0, 1, 2) true .none,
    .triangle (0, 1, 5) true .none,
    .triangle (1, 2, 5) true (.two 6 8),
    .triangle (1, 2, 6) true (.one 8),
    .triangle (1, 3, 6) true .none,
    .triangle (0, 3, 6) false .none,
    .affine 0,
    .affine 1,
    .affine 10,
    .affine 2,
    .affine 3,
    .affine 5,
    .affine 6,
    .affine 7,
    .quad (0, 1, 2, 6) (.one 8)]
    (term_rows% "../../../../Data/TypeII133Triangle/E1H1ppm.txt")⟩

/-- The printed terminal case E1H1ppp. -/
def E1H1ppp : TriangleLeaf :=
  ⟨[.plucker ⟨0, 1, 2, 3, 9⟩ ((0, 2, 9), true),
    .plucker ⟨0, 1, 3, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 3, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨1, 0, 3, 5, 7⟩ ((1, 3, 7), true),
    .plucker ⟨1, 0, 5, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 5, 7, 8⟩ ((1, 7, 8), false),
    .plucker ⟨3, 0, 1, 2, 9⟩ ((1, 3, 9), true),
    .plucker ⟨3, 0, 1, 6, 7⟩ ((3, 6, 7), false),
    .plucker ⟨3, 0, 1, 6, 9⟩ ((3, 6, 9), false),
    .plucker ⟨3, 0, 1, 7, 8⟩ ((3, 7, 8), true),
    .plucker ⟨3, 0, 1, 8, 9⟩ ((3, 8, 9), false),
    .plucker ⟨5, 0, 1, 2, 9⟩ ((1, 5, 9), false),
    .plucker ⟨6, 0, 2, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨7, 1, 2, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 1, 2, 8, 9⟩ ((7, 8, 9), true),
    .mesh (1, 3, 5) (6, 8, 9) ((1, 8, 9), false),
    .mesh (1, 3, 5) (6, 8, 9) ((3, 6, 8), false),
    .mesh (1, 3, 5) (6, 8, 9) ((1, 6, 9), true),
    .mesh (1, 3, 5) (6, 8, 9) ((1, 6, 8), true),
    .mesh (1, 3, 5) (6, 8, 9) ((6, 8, 9), false)],
   .polynomial .e1 [
    .triangle (0, 1, 3) true (.two 6 8)]
    (term_rows% "../../../../Data/TypeII133Triangle/E1H1ppp.txt")⟩

/-- The printed terminal case E1H2mm. -/
def E1H2mm : TriangleLeaf :=
  ⟨[.plucker ⟨0, 1, 3, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨0, 1, 3, 7, 9⟩ ((0, 7, 9), false),
    .plucker ⟨1, 0, 3, 5, 7⟩ ((1, 3, 7), true),
    .plucker ⟨1, 0, 3, 7, 8⟩ ((1, 7, 8), false),
    .plucker ⟨1, 0, 5, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨2, 0, 1, 5, 9⟩ ((0, 2, 9), true),
    .plucker ⟨3, 0, 1, 2, 6⟩ ((1, 3, 6), true),
    .plucker ⟨3, 0, 2, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 0, 2, 6, 9⟩ ((3, 6, 9), true),
    .plucker ⟨3, 0, 2, 7, 8⟩ ((3, 7, 8), true),
    .plucker ⟨3, 0, 2, 7, 9⟩ ((3, 7, 9), true),
    .plucker ⟨5, 0, 1, 2, 9⟩ ((1, 5, 9), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((1, 6, 9), false),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 1, 2, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 2, 8, 9⟩ ((7, 8, 9), true),
    .plucker ⟨8, 0, 1, 3, 6⟩ ((1, 6, 8), false)],
   .polynomial .e1 [
    .triangle (2, 5, 6) true .none,
    .triangle (2, 5, 8) true (.one 6),
    .rightHull,
    .triangle (0, 2, 3) true (.two 8 9),
    .triangle (0, 2, 6) true .none,
    .triangle (0, 2, 8) true .none,
    .triangle (0, 1, 5) true .none,
    .triangle (0, 1, 8) true .none,
    .triangle (0, 3, 6) true .none,
    .triangle (1, 2, 5) true (.two 6 8),
    .triangle (5, 6, 8) false .none,
    .triangle (0, 5, 6) false .none,
    .triangle (0, 5, 8) false .none,
    .triangle (1, 5, 6) false .none,
    .triangle (1, 5, 8) false .none,
    .triangle (1, 3, 8) false .none,
    .affine 0,
    .affine 1,
    .affine 10,
    .affine 11,
    .affine 16,
    .affine 17,
    .affine 18,
    .affine 19,
    .affine 2,
    .affine 3,
    .affine 4,
    .affine 5,
    .affine 6,
    .affine 7,
    .affine 8,
    .affine 9,
    .quad (1, 2, 3, 6) (.two 8 9)]
    (term_rows% "../../../../Data/TypeII133Triangle/E1H2mm.txt")⟩

/-- The printed terminal case E1H2mpmm. -/
def E1H2mpmm : TriangleLeaf :=
  ⟨[.plucker ⟨0, 1, 3, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨0, 1, 3, 7, 9⟩ ((0, 7, 9), false),
    .plucker ⟨1, 0, 3, 5, 7⟩ ((1, 3, 7), true),
    .plucker ⟨1, 0, 3, 5, 9⟩ ((1, 5, 9), false),
    .plucker ⟨1, 0, 3, 6, 8⟩ ((1, 3, 6), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), false),
    .plucker ⟨1, 0, 3, 7, 9⟩ ((1, 7, 9), false),
    .plucker ⟨1, 0, 3, 8, 9⟩ ((1, 8, 9), false),
    .plucker ⟨1, 0, 5, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 5, 7, 8⟩ ((1, 7, 8), false),
    .plucker ⟨2, 0, 1, 5, 9⟩ ((0, 2, 9), true),
    .plucker ⟨3, 0, 1, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 0, 1, 7, 8⟩ ((3, 7, 8), true),
    .plucker ⟨3, 0, 1, 8, 9⟩ ((3, 8, 9), true),
    .plucker ⟨3, 0, 2, 6, 9⟩ ((3, 6, 9), true),
    .plucker ⟨3, 0, 2, 7, 9⟩ ((3, 7, 9), true),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 2, 8, 9⟩ ((7, 8, 9), true)],
   .polynomial .e1 [
    .triangle (2, 5, 6) true .none,
    .rightHull,
    .triangle (2, 7, 8) true .none,
    .triangle (0, 2, 3) true (.two 8 9),
    .triangle (0, 2, 8) true .none,
    .triangle (0, 1, 5) true .none,
    .triangle (0, 1, 8) true .none,
    .triangle (0, 6, 7) true .none,
    .triangle (1, 2, 5) true .none,
    .triangle (1, 2, 8) true .none,
    .triangle (1, 5, 7) true .none,
    .triangle (1, 3, 8) true .none,
    .triangle (5, 6, 8) false .none,
    .triangle (0, 5, 6) false .none,
    .triangle (0, 5, 8) false .none,
    .triangle (0, 6, 8) false .none,
    .triangle (1, 6, 8) false .none,
    .affine 0,
    .affine 1,
    .affine 10,
    .affine 11,
    .affine 12,
    .affine 13,
    .affine 15,
    .affine 16,
    .affine 17,
    .affine 18,
    .affine 19,
    .affine 2,
    .affine 24,
    .affine 25,
    .affine 3,
    .affine 5,
    .affine 6,
    .affine 8,
    .affine 9]
    (term_rows% "../../../../Data/TypeII133Triangle/E1H2mpmm.txt")⟩

/-- The printed terminal case E1H2mpmp. -/
def E1H2mpmp : TriangleLeaf :=
  ⟨[.plucker ⟨0, 1, 3, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨0, 1, 3, 7, 9⟩ ((0, 7, 9), false),
    .plucker ⟨1, 0, 3, 5, 7⟩ ((1, 3, 7), true),
    .plucker ⟨1, 0, 3, 5, 9⟩ ((1, 5, 9), false),
    .plucker ⟨1, 0, 3, 7, 9⟩ ((1, 7, 9), false),
    .plucker ⟨1, 0, 3, 8, 9⟩ ((1, 8, 9), false),
    .plucker ⟨1, 0, 5, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 5, 7, 8⟩ ((1, 7, 8), false),
    .plucker ⟨2, 0, 1, 5, 9⟩ ((0, 2, 9), true),
    .plucker ⟨3, 0, 1, 2, 6⟩ ((1, 3, 6), true),
    .plucker ⟨3, 0, 1, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 0, 1, 7, 8⟩ ((3, 7, 8), true),
    .plucker ⟨3, 0, 1, 8, 9⟩ ((3, 8, 9), true),
    .plucker ⟨3, 0, 2, 6, 9⟩ ((3, 6, 9), true),
    .plucker ⟨3, 0, 2, 7, 9⟩ ((3, 7, 9), true),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((1, 6, 9), false),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 2, 8, 9⟩ ((7, 8, 9), true)],
   .polynomial .e1 [
    .triangle (2, 5, 6) true .none,
    .triangle (0, 1, 6) true (.one 8),
    .triangle (1, 6, 8) true .none,
    .triangle (0, 5, 6) false .none,
    .triangle (0, 6, 8) false .none,
    .triangle (1, 5, 6) false (.one 8),
    .triangle (1, 5, 8) false .none,
    .affine 1,
    .affine 17,
    .affine 2,
    .affine 8,
    .quad (0, 1, 6, 5) (.two 7 8)]
    (term_rows% "../../../../Data/TypeII133Triangle/E1H2mpmp.txt")⟩

/-- The printed terminal case E1H2mpp. -/
def E1H2mpp : TriangleLeaf :=
  ⟨[.plucker ⟨0, 1, 3, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨0, 1, 3, 7, 9⟩ ((0, 7, 9), false),
    .plucker ⟨1, 0, 3, 5, 7⟩ ((1, 3, 7), true),
    .plucker ⟨1, 0, 5, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 5, 7, 8⟩ ((1, 7, 8), false),
    .plucker ⟨2, 0, 1, 5, 9⟩ ((0, 2, 9), true),
    .plucker ⟨3, 0, 1, 2, 6⟩ ((1, 3, 6), true),
    .plucker ⟨3, 0, 1, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 0, 1, 6, 9⟩ ((3, 6, 9), true),
    .plucker ⟨3, 0, 1, 7, 8⟩ ((3, 7, 8), true),
    .plucker ⟨3, 0, 1, 7, 9⟩ ((3, 7, 9), true),
    .plucker ⟨5, 0, 1, 2, 9⟩ ((1, 5, 9), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((1, 6, 9), false),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 1, 2, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 2, 8, 9⟩ ((7, 8, 9), true)],
   .nomesh (1, 3, 5) (6, 8, 9)⟩

/-- The printed terminal case E1H2pm. -/
def E1H2pm : TriangleLeaf :=
  ⟨[.plucker ⟨0, 1, 2, 3, 9⟩ ((0, 2, 9), true),
    .plucker ⟨0, 1, 3, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨1, 0, 3, 5, 7⟩ ((1, 3, 7), true),
    .plucker ⟨1, 0, 3, 7, 8⟩ ((1, 7, 8), false),
    .plucker ⟨1, 0, 5, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨3, 0, 1, 2, 6⟩ ((1, 3, 6), true),
    .plucker ⟨3, 0, 1, 2, 9⟩ ((1, 3, 9), true),
    .plucker ⟨3, 0, 2, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 0, 2, 7, 8⟩ ((3, 7, 8), true),
    .plucker ⟨3, 0, 2, 8, 9⟩ ((3, 8, 9), false),
    .plucker ⟨5, 0, 1, 2, 9⟩ ((1, 5, 9), false),
    .plucker ⟨7, 1, 2, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 1, 2, 8, 9⟩ ((7, 8, 9), true),
    .plucker ⟨8, 0, 1, 3, 6⟩ ((1, 6, 8), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), true),
    .mesh (0, 3, 5) (6, 7, 9) ((3, 6, 9), false),
    .mesh (0, 3, 5) (6, 7, 9) ((3, 6, 7), false),
    .mesh (0, 3, 5) (6, 7, 9) ((6, 7, 9), false),
    .mesh (0, 3, 5) (6, 7, 9) ((0, 7, 9), false),
    .mesh (0, 3, 5) (6, 7, 9) ((0, 6, 9), true),
    .mesh (0, 3, 5) (6, 7, 9) ((3, 7, 9), false)],
   .polynomial .e1 [
    .triangle (2, 5, 6) true .none,
    .triangle (2, 5, 8) true (.one 6),
    .rightHull,
    .triangle (2, 7, 8) true .none,
    .triangle (0, 2, 8) true .none,
    .triangle (0, 1, 8) true .none,
    .triangle (0, 3, 6) true .none,
    .triangle (1, 2, 8) true .none,
    .triangle (1, 5, 7) true .none,
    .triangle (5, 6, 8) false .none,
    .triangle (0, 5, 6) false .none,
    .triangle (0, 5, 8) false .none,
    .triangle (0, 6, 8) false .none,
    .triangle (1, 5, 8) false .none,
    .triangle (1, 3, 8) false .none,
    .affine 1,
    .affine 10,
    .affine 11,
    .affine 15,
    .affine 18,
    .affine 19,
    .affine 2,
    .affine 24,
    .affine 3,
    .affine 4,
    .affine 5,
    .affine 6,
    .affine 7]
    (term_rows% "../../../../Data/TypeII133Triangle/E1H2pm.txt")⟩

/-- The printed terminal case E1H2pp. -/
def E1H2pp : TriangleLeaf :=
  ⟨[.plucker ⟨0, 1, 2, 3, 9⟩ ((0, 2, 9), true),
    .plucker ⟨0, 1, 3, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨1, 0, 3, 5, 7⟩ ((1, 3, 7), true),
    .plucker ⟨1, 0, 5, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 5, 7, 8⟩ ((1, 7, 8), false),
    .plucker ⟨3, 0, 1, 2, 6⟩ ((1, 3, 6), true),
    .plucker ⟨3, 0, 1, 2, 9⟩ ((1, 3, 9), true),
    .plucker ⟨3, 0, 1, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 0, 1, 7, 8⟩ ((3, 7, 8), true),
    .plucker ⟨3, 0, 1, 8, 9⟩ ((3, 8, 9), false),
    .plucker ⟨5, 0, 1, 2, 9⟩ ((1, 5, 9), false),
    .plucker ⟨7, 1, 2, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 1, 2, 8, 9⟩ ((7, 8, 9), true),
    .mesh (0, 3, 5) (6, 7, 9) ((3, 6, 9), false),
    .mesh (0, 3, 5) (6, 7, 9) ((3, 6, 7), false),
    .mesh (0, 3, 5) (6, 7, 9) ((6, 7, 9), false),
    .mesh (0, 3, 5) (6, 7, 9) ((0, 7, 9), false),
    .mesh (0, 3, 5) (6, 7, 9) ((0, 6, 9), true),
    .mesh (0, 3, 5) (6, 7, 9) ((3, 7, 9), false)],
   .nomesh (1, 3, 5) (6, 8, 9)⟩

/-- The printed terminal case E1H3m. -/
def E1H3m : TriangleLeaf :=
  ⟨[.plucker ⟨0, 1, 3, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨0, 1, 3, 7, 9⟩ ((0, 7, 9), false),
    .plucker ⟨0, 1, 3, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨1, 0, 3, 5, 7⟩ ((1, 3, 7), true),
    .plucker ⟨1, 0, 5, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 5, 7, 8⟩ ((1, 7, 8), false),
    .plucker ⟨2, 0, 1, 5, 9⟩ ((0, 2, 9), true),
    .plucker ⟨3, 0, 1, 2, 6⟩ ((1, 3, 6), true),
    .plucker ⟨3, 0, 1, 2, 8⟩ ((1, 3, 8), true),
    .plucker ⟨3, 0, 2, 6, 9⟩ ((3, 6, 9), true),
    .plucker ⟨3, 0, 2, 7, 9⟩ ((3, 7, 9), true),
    .plucker ⟨3, 0, 2, 8, 9⟩ ((3, 8, 9), true),
    .plucker ⟨5, 0, 1, 2, 9⟩ ((1, 5, 9), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((1, 6, 9), false),
    .plucker ⟨6, 0, 2, 3, 8⟩ ((3, 6, 8), true),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 1, 2, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 2, 3, 8⟩ ((3, 7, 8), true),
    .plucker ⟨7, 0, 2, 8, 9⟩ ((7, 8, 9), true),
    .plucker ⟨8, 0, 1, 2, 9⟩ ((1, 8, 9), false)],
   .polynomial .global [
    .triangle (2, 5, 6) true .none,
    .rightHull,
    .triangle (0, 3, 6) true (.one 8),
    .triangle (0, 3, 8) true .none,
    .triangle (0, 6, 8) false .none,
    .triangle (1, 5, 8) false .none,
    .affine 1,
    .affine 10,
    .affine 11,
    .affine 16,
    .affine 17,
    .affine 18,
    .affine 19,
    .affine 4,
    .affine 6,
    .affine 8,
    .affine 9,
    .ear (0, 2, 5) (6, 7, 8) 0,
    .quad (0, 1, 8, 5) (.one 7),
    .quad (0, 8, 6, 5) (.one 7)]
    (term_rows% "../../../../Data/TypeII133Triangle/E1H3m.txt")⟩

/-- The printed terminal case E1H3p. -/
def E1H3p : TriangleLeaf :=
  ⟨[.plucker ⟨0, 1, 2, 3, 9⟩ ((0, 2, 9), true),
    .plucker ⟨1, 0, 3, 5, 7⟩ ((1, 3, 7), true),
    .plucker ⟨1, 0, 5, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 5, 7, 8⟩ ((1, 7, 8), false),
    .plucker ⟨3, 0, 1, 2, 6⟩ ((1, 3, 6), true),
    .plucker ⟨3, 0, 1, 2, 8⟩ ((1, 3, 8), true),
    .plucker ⟨3, 0, 1, 2, 9⟩ ((1, 3, 9), true),
    .plucker ⟨5, 0, 1, 2, 9⟩ ((1, 5, 9), false),
    .plucker ⟨6, 0, 2, 3, 8⟩ ((3, 6, 8), true),
    .plucker ⟨7, 0, 2, 3, 8⟩ ((3, 7, 8), true),
    .plucker ⟨7, 1, 2, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 1, 2, 8, 9⟩ ((7, 8, 9), true)],
   .four (0, 3, 5) ![6, 7, 8, 9] true⟩


def root (dh : Fin 4) (sign : Bool) : TriangleTree :=
  ![(if sign then .leaf E1H0p else .leaf E1H0m),
   (if sign then .split (1, 3, 6) (.leaf E1H1pm) (.split (1, 3, 8) (.leaf E1H1ppm) (.leaf E1H1ppp)) else .leaf E1H1m),
   (if sign then .split (1, 3, 8) (.leaf E1H2pm) (.leaf E1H2pp) else .split (1, 3, 8) (.leaf E1H2mm) (.split (1, 3, 9) (.split (1, 6, 8) (.leaf E1H2mpmm) (.leaf E1H2mpmp)) (.leaf E1H2mpp))),
   (if sign then .leaf E1H3p else .leaf E1H3m)] dh

theorem checked (dh : Fin 4) (sign : Bool) : (root dh sign).check .one (triangleRoot .one dh sign) = true := by
  fin_cases dh <;> cases sign <;> decide +kernel

end Heilbronn.Ten.AdjacentCorners.OneThreeThree.TriangleTables.E1
