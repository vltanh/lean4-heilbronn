module

public import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.RowGeometry
public import Heilbronn.Ten.SignTrace

/-! The finite sign traces in C1_SIDE_PAIR_OPPOSITE_CENTRAL.md. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.SidePairOppositeCentral

open Cover SignTrace
open Nine.QuadrilateralHull (ConvexQuad InQuad)
open Nine.OppositeCorners (abs_sarea_ge ge_of_abs_ge le_neg_of_abs_ge)

set_option maxRecDepth 4096

/-- Triangle exclusion supplies the only sign update beside the Plücker relation. -/
theorem exclude_second {A B C I T : Point} (hI : InTriangle I A B C)
    (h₁ : 0 < sarea A B T) (h₂ : 0 < sarea B C T)
    (hnz : sarea C A T ≠ 0) (hu : sarea A B C < 347 / 500)
    (hm : (93 / 2000 : ℝ) ≤ minTriangleArea ![A, B, C, I, T]) :
    sarea C A T < 0 := by
  by_contra! h
  exact (not_lt_of_ge hu.le) (pair_triangle_cost hI ⟨h₁, h₂, lt_of_le_of_ne h (Ne.symm hnz)⟩ hm)

theorem Placement.nonzero {lowerPoint : Bool} {x : ℕ → ℝ} (p : Placement lowerPoint x)
    {a b c : Fin 10} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    sarea (cloud x a) (cloud x b) (cloud x c) ≠ 0 := by
  have h := abs_sarea_ge p.doubled a b c hab hbc hac
  intro hz
  rw [hz, abs_zero] at h
  norm_num at h


def initialC0 : List SFact := [
  ((0, 1, 2), false), ((0, 1, 3), false), ((0, 1, 4), false), ((0, 2, 3), true), ((0, 2, 4), true),
  ((0, 3, 4), true), ((1, 2, 3), true), ((1, 2, 4), true), ((1, 3, 4), true), ((2, 3, 4), true),
  ((0, 7, 8), true), ((0, 7, 9), true), ((0, 8, 9), true), ((2, 7, 8), true), ((3, 7, 8), false),
  ((3, 7, 9), false), ((3, 8, 9), false), ((4, 7, 9), false), ((4, 8, 9), false), ((0, 3, 5), true),
  ((0, 3, 6), true), ((0, 5, 9), true), ((0, 6, 9), true), ((0, 1, 5), false), ((0, 2, 5), true),
  ((1, 2, 5), true), ((1, 4, 5), false), ((2, 3, 5), true), ((3, 4, 5), true), ((0, 1, 6), false),
  ((0, 2, 6), true), ((1, 2, 6), true), ((1, 4, 6), false), ((2, 3, 6), true), ((3, 4, 6), true),
  ((0, 1, 7), false), ((0, 2, 7), true), ((1, 2, 7), true), ((1, 4, 7), false), ((2, 3, 7), false),
  ((3, 4, 7), true), ((0, 3, 7), false), ((0, 4, 7), false), ((1, 3, 7), false), ((2, 4, 7), false),
  ((0, 1, 8), false), ((0, 2, 8), true), ((1, 2, 8), true), ((1, 4, 8), false), ((2, 3, 8), false),
  ((3, 4, 8), true), ((0, 3, 8), false), ((0, 4, 8), false), ((1, 3, 8), false), ((2, 4, 8), false),
  ((0, 1, 9), false), ((0, 2, 9), true), ((1, 2, 9), true), ((1, 4, 9), true), ((2, 3, 9), true),
  ((3, 4, 9), true), ((0, 3, 9), true), ((0, 4, 9), true), ((1, 3, 9), true), ((2, 4, 9), true),
  ((2, 5, 7), false), ((3, 5, 7), true), ((2, 5, 8), false), ((3, 5, 8), true), ((1, 5, 9), true),
  ((2, 6, 7), false), ((3, 6, 7), true), ((2, 6, 8), false), ((3, 6, 8), true), ((1, 6, 9), true),
  ((0, 5, 6), true), ((0, 4, 5), false)
]

def C0Signs1 : List SFact := ((0, 4, 6), true) :: initialC0

def C0Plucker2 : List (Plucker × SFact) := [
  ⟨⟨0, 1, 3, 5, 7⟩, ((0, 5, 7), false)⟩,
  ⟨⟨0, 1, 3, 5, 8⟩, ((0, 5, 8), false)⟩,
  ⟨⟨0, 1, 3, 6, 7⟩, ((0, 6, 7), false)⟩,
  ⟨⟨0, 1, 3, 6, 8⟩, ((0, 6, 8), false)⟩,
  ⟨⟨1, 0, 3, 7, 9⟩, ((1, 7, 9), true)⟩,
  ⟨⟨1, 0, 3, 8, 9⟩, ((1, 8, 9), true)⟩,
  ⟨⟨2, 0, 3, 7, 9⟩, ((2, 7, 9), true)⟩,
  ⟨⟨2, 0, 3, 8, 9⟩, ((2, 8, 9), true)⟩,
  ⟨⟨4, 0, 1, 2, 6⟩, ((2, 4, 6), true)⟩,
  ⟨⟨4, 0, 1, 5, 6⟩, ((4, 5, 6), false)⟩,
  ⟨⟨4, 0, 1, 6, 7⟩, ((4, 6, 7), true)⟩,
  ⟨⟨4, 0, 1, 6, 8⟩, ((4, 6, 8), true)⟩,
  ⟨⟨4, 0, 1, 6, 9⟩, ((4, 6, 9), false)⟩,
  ⟨⟨4, 0, 3, 5, 9⟩, ((4, 5, 9), false)⟩
]

def C0Signs2 : List SFact := ((4, 5, 9), false) :: ((4, 6, 9), false) :: ((4, 6, 8), true) :: ((4, 6, 7), true) :: ((4, 5, 6), false) :: ((2, 4, 6), true) :: ((2, 8, 9), true) :: ((2, 7, 9), true) :: ((1, 8, 9), true) :: ((1, 7, 9), true) :: ((0, 6, 8), false) :: ((0, 6, 7), false) :: ((0, 5, 8), false) :: ((0, 5, 7), false) :: C0Signs1

def C0Signs3 : List SFact := ((2, 4, 5), false) :: C0Signs2

def C0Plucker4 : List (Plucker × SFact) := [
  ⟨⟨2, 0, 4, 5, 6⟩, ((2, 5, 6), true)⟩,
  ⟨⟨2, 0, 4, 5, 9⟩, ((2, 5, 9), true)⟩
]

def C0Signs4 : List SFact := ((2, 5, 9), true) :: ((2, 5, 6), true) :: C0Signs3

def finalC0 : List SFact := C0Signs4

theorem traceC0 {x : ℕ → ℝ} (p : Placement false x) (hx : Box false x)
    (h0 : AllHold (SFact.Holds (physicalPoint x)) initialC0) :
    AllHold (SFact.Holds (physicalPoint x)) finalC0 := by
  have e1 : sarea (cloud x 0) (cloud x 3) (cloud x 4) = (sarea (cloud x 0) (cloud x 3) (cloud x 4)) := by unfold sarea; ring
  have bound1 : sarea (cloud x 0) (cloud x 3) (cloud x 4) < 347 / 500 := by
    rw [e1]
    exact (upper0_ODF hx).trans_lt (by norm_num)
  have out1 := exclude_second (A := cloud x 0) (B := cloud x 3)
    (C := cloud x 4) (I := cloud x 5) (T := cloud x 6)
    ⟨(Bracket.read_sound (b := (0, 3, 5)) (sg := true) h0 (by decide +kernel)), (Bracket.read_sound (b := (3, 4, 5)) (sg := true) h0 (by decide +kernel)), (Bracket.read_sound (b := (4, 0, 5)) (sg := true) h0 (by decide +kernel))⟩ (Bracket.read_sound (b := (0, 3, 6)) (sg := true) h0 (by decide +kernel)) (Bracket.read_sound (b := (3, 4, 6)) (sg := true) h0 (by decide +kernel))
    (p.nonzero (by decide : (4 : Fin 10) ≠ 0) (by decide : (0 : Fin 10) ≠ 6) (by decide : (4 : Fin 10) ≠ 6)) bound1 (Heilbronn.min_sub p.minArea ![(cloud x 0), (cloud x 3), (cloud x 4), (cloud x 5), (cloud x 6)] ![0, 3, 4, 5, 6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
  have h1 : AllHold (SFact.Holds (physicalPoint x)) C0Signs1 := by
    intro f hf
    rcases List.mem_cons.mp (show f ∈ ((0, 4, 6), true) :: initialC0 from hf) with rfl | hf
    · exact Bracket.fact_intro (4, 0, 6) false out1
    · exact h0 f hf
  have h2 := applyTrace_sound (steps := C0Plucker2) (done := C0Signs2) h1 (by decide +kernel)
  have e3 : sarea (cloud x 4) (cloud x 1) (cloud x 2) = (sarea (cloud x 1) (cloud x 2) (cloud x 4)) := by unfold sarea; ring
  have bound3 : sarea (cloud x 4) (cloud x 1) (cloud x 2) < 347 / 500 := by
    rw [e3]
    exact (upper0_HCF hx).trans_lt (by norm_num)
  have out3 := exclude_second (A := cloud x 4) (B := cloud x 1)
    (C := cloud x 2) (I := cloud x 6) (T := cloud x 5)
    ⟨(Bracket.read_sound (b := (4, 1, 6)) (sg := true) h2 (by decide +kernel)), (Bracket.read_sound (b := (1, 2, 6)) (sg := true) h2 (by decide +kernel)), (Bracket.read_sound (b := (2, 4, 6)) (sg := true) h2 (by decide +kernel))⟩ (Bracket.read_sound (b := (4, 1, 5)) (sg := true) h2 (by decide +kernel)) (Bracket.read_sound (b := (1, 2, 5)) (sg := true) h2 (by decide +kernel))
    (p.nonzero (by decide : (2 : Fin 10) ≠ 4) (by decide : (4 : Fin 10) ≠ 5) (by decide : (2 : Fin 10) ≠ 5)) bound3 (Heilbronn.min_sub p.minArea ![(cloud x 4), (cloud x 1), (cloud x 2), (cloud x 6), (cloud x 5)] ![4, 1, 2, 6, 5] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
  have h3 : AllHold (SFact.Holds (physicalPoint x)) C0Signs3 := by
    intro f hf
    rcases List.mem_cons.mp (show f ∈ ((2, 4, 5), false) :: C0Signs2 from hf) with rfl | hf
    · exact Bracket.fact_intro (2, 4, 5) false out3
    · exact h2 f hf
  have h4 := applyTrace_sound (steps := C0Plucker4) (done := C0Signs4) h3 (by decide +kernel)
  exact h4

/-- The initial list for case 1, with the last sign determining the row. -/
def initialC1 (hpq : Bool) : List SFact := [
  ((0, 1, 2), false), ((0, 1, 3), false), ((0, 1, 4), false), ((0, 2, 3), true), ((0, 2, 4), true),
  ((0, 3, 4), true), ((1, 2, 3), true), ((1, 2, 4), true), ((1, 3, 4), true), ((2, 3, 4), true),
  ((0, 7, 8), true), ((0, 7, 9), true), ((0, 8, 9), true), ((2, 7, 8), true), ((3, 7, 8), false),
  ((3, 7, 9), false), ((3, 8, 9), false), ((4, 7, 9), false), ((4, 8, 9), false), ((0, 3, 5), true),
  ((0, 3, 6), true), ((0, 5, 9), true), ((0, 6, 9), true), ((0, 1, 5), false), ((0, 2, 5), true),
  ((1, 2, 5), false), ((1, 3, 5), false), ((1, 4, 5), false), ((2, 3, 5), true), ((2, 4, 5), true),
  ((3, 4, 5), true), ((0, 1, 6), false), ((0, 2, 6), true), ((1, 2, 6), true), ((1, 4, 6), false),
  ((2, 3, 6), true), ((3, 4, 6), true), ((0, 1, 7), false), ((0, 2, 7), true), ((1, 2, 7), true),
  ((1, 4, 7), false), ((2, 3, 7), false), ((3, 4, 7), true), ((0, 3, 7), false), ((0, 4, 7), false),
  ((1, 3, 7), false), ((2, 4, 7), false), ((0, 1, 8), false), ((0, 2, 8), true), ((1, 2, 8), true),
  ((1, 4, 8), false), ((2, 3, 8), false), ((3, 4, 8), true), ((0, 3, 8), false), ((0, 4, 8), false),
  ((1, 3, 8), false), ((2, 4, 8), false), ((0, 1, 9), false), ((0, 2, 9), true), ((1, 2, 9), true),
  ((1, 4, 9), true), ((2, 3, 9), true), ((3, 4, 9), true), ((0, 3, 9), true), ((0, 4, 9), true),
  ((1, 3, 9), true), ((2, 4, 9), true), ((2, 5, 7), false), ((3, 5, 7), true), ((2, 5, 8), false),
  ((3, 5, 8), true), ((1, 5, 9), true), ((2, 6, 7), false), ((3, 6, 7), true), ((2, 6, 8), false),
  ((3, 6, 8), true), ((1, 6, 9), true), ((1, 5, 6), true), ((2, 5, 6), false), ((1, 5, 7), true),
  ((1, 5, 8), true), ((2, 5, 9), false), ((5, 7, 9), true), ((5, 8, 9), true), ((1, 7, 8), hpq)
]

abbrev initialC1m : List SFact := initialC1 false
abbrev initialC1p : List SFact := initialC1 true

def C1mSigns1 : List SFact := ((2, 6, 9), true) :: initialC1m

def C1mSigns2 : List SFact := ((2, 7, 9), true) :: C1mSigns1

def C1mSigns3 : List SFact := ((2, 8, 9), true) :: C1mSigns2

def C1mSigns4 : List SFact := ((1, 6, 7), false) :: C1mSigns3

def C1mSigns5 : List SFact := ((1, 7, 9), true) :: C1mSigns4

def C1mPlucker6 : List (Plucker × SFact) := [
  ⟨⟨0, 1, 3, 5, 7⟩, ((0, 5, 7), false)⟩,
  ⟨⟨0, 1, 3, 5, 8⟩, ((0, 5, 8), false)⟩,
  ⟨⟨0, 1, 3, 6, 7⟩, ((0, 6, 7), false)⟩,
  ⟨⟨0, 1, 3, 6, 8⟩, ((0, 6, 8), false)⟩,
  ⟨⟨1, 0, 3, 8, 9⟩, ((1, 8, 9), true)⟩,
  ⟨⟨1, 0, 6, 7, 8⟩, ((1, 6, 8), false)⟩,
  ⟨⟨3, 0, 1, 5, 9⟩, ((3, 5, 9), false)⟩,
  ⟨⟨4, 1, 2, 5, 7⟩, ((4, 5, 7), true)⟩,
  ⟨⟨4, 1, 2, 5, 8⟩, ((4, 5, 8), true)⟩,
  ⟨⟨4, 1, 2, 5, 9⟩, ((4, 5, 9), false)⟩,
  ⟨⟨4, 1, 3, 6, 9⟩, ((4, 6, 9), false)⟩,
  ⟨⟨6, 1, 2, 5, 7⟩, ((5, 6, 7), false)⟩,
  ⟨⟨6, 1, 2, 5, 8⟩, ((5, 6, 8), false)⟩,
  ⟨⟨6, 1, 2, 5, 9⟩, ((5, 6, 9), true)⟩,
  ⟨⟨7, 0, 1, 4, 8⟩, ((4, 7, 8), false)⟩,
  ⟨⟨7, 0, 1, 6, 8⟩, ((6, 7, 8), false)⟩,
  ⟨⟨7, 0, 1, 8, 9⟩, ((7, 8, 9), false)⟩
]

def C1mSigns6 : List SFact := ((7, 8, 9), false) :: ((6, 7, 8), false) :: ((4, 7, 8), false) :: ((5, 6, 9), true) :: ((5, 6, 8), false) :: ((5, 6, 7), false) :: ((4, 6, 9), false) :: ((4, 5, 9), false) :: ((4, 5, 8), true) :: ((4, 5, 7), true) :: ((3, 5, 9), false) :: ((1, 6, 8), false) :: ((1, 8, 9), true) :: ((0, 6, 8), false) :: ((0, 6, 7), false) :: ((0, 5, 8), false) :: ((0, 5, 7), false) :: C1mSigns5

def C1mSigns7 : List SFact := ((6, 7, 9), false) :: C1mSigns6

def C1mPlucker8 : List (Plucker × SFact) := [
  ⟨⟨6, 0, 7, 8, 9⟩, ((6, 8, 9), false)⟩
]

def C1mSigns8 : List SFact := ((6, 8, 9), false) :: C1mSigns7

def finalC1m : List SFact := C1mSigns8

theorem traceC1m {x : ℕ → ℝ} (p : Placement true x) (hx : Box true x)
    (h0 : AllHold (SFact.Holds (physicalPoint x)) initialC1m) :
    AllHold (SFact.Holds (physicalPoint x)) finalC1m := by
  have e1 : sarea (cloud x 9) (cloud x 0) (cloud x 2) = (sarea (cloud x 0) (cloud x 2) (cloud x 9)) := by unfold sarea; ring
  have bound1 : sarea (cloud x 9) (cloud x 0) (cloud x 2) < 347 / 500 := by
    rw [e1]
    exact (upper1_OCR hx).trans_lt (by norm_num)
  have out1 := exclude_second (A := cloud x 9) (B := cloud x 0)
    (C := cloud x 2) (I := cloud x 5) (T := cloud x 6)
    ⟨(Bracket.read_sound (b := (9, 0, 5)) (sg := true) h0 (by decide +kernel)), (Bracket.read_sound (b := (0, 2, 5)) (sg := true) h0 (by decide +kernel)), (Bracket.read_sound (b := (2, 9, 5)) (sg := true) h0 (by decide +kernel))⟩ (Bracket.read_sound (b := (9, 0, 6)) (sg := true) h0 (by decide +kernel)) (Bracket.read_sound (b := (0, 2, 6)) (sg := true) h0 (by decide +kernel))
    (p.nonzero (by decide : (2 : Fin 10) ≠ 9) (by decide : (9 : Fin 10) ≠ 6) (by decide : (2 : Fin 10) ≠ 6)) bound1 (Heilbronn.min_sub p.minArea ![(cloud x 9), (cloud x 0), (cloud x 2), (cloud x 5), (cloud x 6)] ![9, 0, 2, 5, 6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
  have h1 : AllHold (SFact.Holds (physicalPoint x)) C1mSigns1 := by
    intro f hf
    rcases List.mem_cons.mp (show f ∈ ((2, 6, 9), true) :: initialC1m from hf) with rfl | hf
    · exact Bracket.fact_intro (2, 9, 6) false out1
    · exact h0 f hf
  have e2 : sarea (cloud x 9) (cloud x 0) (cloud x 2) = (sarea (cloud x 0) (cloud x 2) (cloud x 9)) := by unfold sarea; ring
  have bound2 : sarea (cloud x 9) (cloud x 0) (cloud x 2) < 347 / 500 := by
    rw [e2]
    exact (upper1_OCR hx).trans_lt (by norm_num)
  have out2 := exclude_second (A := cloud x 9) (B := cloud x 0)
    (C := cloud x 2) (I := cloud x 5) (T := cloud x 7)
    ⟨(Bracket.read_sound (b := (9, 0, 5)) (sg := true) h1 (by decide +kernel)), (Bracket.read_sound (b := (0, 2, 5)) (sg := true) h1 (by decide +kernel)), (Bracket.read_sound (b := (2, 9, 5)) (sg := true) h1 (by decide +kernel))⟩ (Bracket.read_sound (b := (9, 0, 7)) (sg := true) h1 (by decide +kernel)) (Bracket.read_sound (b := (0, 2, 7)) (sg := true) h1 (by decide +kernel))
    (p.nonzero (by decide : (2 : Fin 10) ≠ 9) (by decide : (9 : Fin 10) ≠ 7) (by decide : (2 : Fin 10) ≠ 7)) bound2 (Heilbronn.min_sub p.minArea ![(cloud x 9), (cloud x 0), (cloud x 2), (cloud x 5), (cloud x 7)] ![9, 0, 2, 5, 7] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
  have h2 : AllHold (SFact.Holds (physicalPoint x)) C1mSigns2 := by
    intro f hf
    rcases List.mem_cons.mp (show f ∈ ((2, 7, 9), true) :: C1mSigns1 from hf) with rfl | hf
    · exact Bracket.fact_intro (2, 9, 7) false out2
    · exact h1 f hf
  have e3 : sarea (cloud x 9) (cloud x 0) (cloud x 2) = (sarea (cloud x 0) (cloud x 2) (cloud x 9)) := by unfold sarea; ring
  have bound3 : sarea (cloud x 9) (cloud x 0) (cloud x 2) < 347 / 500 := by
    rw [e3]
    exact (upper1_OCR hx).trans_lt (by norm_num)
  have out3 := exclude_second (A := cloud x 9) (B := cloud x 0)
    (C := cloud x 2) (I := cloud x 5) (T := cloud x 8)
    ⟨(Bracket.read_sound (b := (9, 0, 5)) (sg := true) h2 (by decide +kernel)), (Bracket.read_sound (b := (0, 2, 5)) (sg := true) h2 (by decide +kernel)), (Bracket.read_sound (b := (2, 9, 5)) (sg := true) h2 (by decide +kernel))⟩ (Bracket.read_sound (b := (9, 0, 8)) (sg := true) h2 (by decide +kernel)) (Bracket.read_sound (b := (0, 2, 8)) (sg := true) h2 (by decide +kernel))
    (p.nonzero (by decide : (2 : Fin 10) ≠ 9) (by decide : (9 : Fin 10) ≠ 8) (by decide : (2 : Fin 10) ≠ 8)) bound3 (Heilbronn.min_sub p.minArea ![(cloud x 9), (cloud x 0), (cloud x 2), (cloud x 5), (cloud x 8)] ![9, 0, 2, 5, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
  have h3 : AllHold (SFact.Holds (physicalPoint x)) C1mSigns3 := by
    intro f hf
    rcases List.mem_cons.mp (show f ∈ ((2, 8, 9), true) :: C1mSigns2 from hf) with rfl | hf
    · exact Bracket.fact_intro (2, 9, 8) false out3
    · exact h2 f hf
  have e4 : sarea (cloud x 1) (cloud x 2) (cloud x 7) = (sarea (cloud x 1) (cloud x 2) (cloud x 7)) := by unfold sarea; ring
  have bound4 : sarea (cloud x 1) (cloud x 2) (cloud x 7) < 347 / 500 := by
    rw [e4]
    exact (upper1_HCP hx).trans_lt (by norm_num)
  have out4 := exclude_second (A := cloud x 1) (B := cloud x 2)
    (C := cloud x 7) (I := cloud x 8) (T := cloud x 6)
    ⟨(Bracket.read_sound (b := (1, 2, 8)) (sg := true) h3 (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 8)) (sg := true) h3 (by decide +kernel)), (Bracket.read_sound (b := (7, 1, 8)) (sg := true) h3 (by decide +kernel))⟩ (Bracket.read_sound (b := (1, 2, 6)) (sg := true) h3 (by decide +kernel)) (Bracket.read_sound (b := (2, 7, 6)) (sg := true) h3 (by decide +kernel))
    (p.nonzero (by decide : (7 : Fin 10) ≠ 1) (by decide : (1 : Fin 10) ≠ 6) (by decide : (7 : Fin 10) ≠ 6)) bound4 (Heilbronn.min_sub p.minArea ![(cloud x 1), (cloud x 2), (cloud x 7), (cloud x 8), (cloud x 6)] ![1, 2, 7, 8, 6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
  have h4 : AllHold (SFact.Holds (physicalPoint x)) C1mSigns4 := by
    intro f hf
    rcases List.mem_cons.mp (show f ∈ ((1, 6, 7), false) :: C1mSigns3 from hf) with rfl | hf
    · exact Bracket.fact_intro (7, 1, 6) false out4
    · exact h3 f hf
  have e5 : sarea (cloud x 1) (cloud x 2) (cloud x 7) = (sarea (cloud x 1) (cloud x 2) (cloud x 7)) := by unfold sarea; ring
  have bound5 : sarea (cloud x 1) (cloud x 2) (cloud x 7) < 347 / 500 := by
    rw [e5]
    exact (upper1_HCP hx).trans_lt (by norm_num)
  have out5 := exclude_second (A := cloud x 1) (B := cloud x 2)
    (C := cloud x 7) (I := cloud x 8) (T := cloud x 9)
    ⟨(Bracket.read_sound (b := (1, 2, 8)) (sg := true) h4 (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 8)) (sg := true) h4 (by decide +kernel)), (Bracket.read_sound (b := (7, 1, 8)) (sg := true) h4 (by decide +kernel))⟩ (Bracket.read_sound (b := (1, 2, 9)) (sg := true) h4 (by decide +kernel)) (Bracket.read_sound (b := (2, 7, 9)) (sg := true) h4 (by decide +kernel))
    (p.nonzero (by decide : (7 : Fin 10) ≠ 1) (by decide : (1 : Fin 10) ≠ 9) (by decide : (7 : Fin 10) ≠ 9)) bound5 (Heilbronn.min_sub p.minArea ![(cloud x 1), (cloud x 2), (cloud x 7), (cloud x 8), (cloud x 9)] ![1, 2, 7, 8, 9] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
  have h5 : AllHold (SFact.Holds (physicalPoint x)) C1mSigns5 := by
    intro f hf
    rcases List.mem_cons.mp (show f ∈ ((1, 7, 9), true) :: C1mSigns4 from hf) with rfl | hf
    · exact Bracket.fact_intro (7, 1, 9) false out5
    · exact h4 f hf
  have h6 := applyTrace_sound (steps := C1mPlucker6) (done := C1mSigns6) h5 (by decide +kernel)
  have e7 : sarea (cloud x 9) (cloud x 2) (cloud x 7) = (sarea (cloud x 2) (cloud x 7) (cloud x 9)) := by unfold sarea; ring
  have bound7 : sarea (cloud x 9) (cloud x 2) (cloud x 7) < 347 / 500 := by
    rw [e7]
    exact (upper1_CPR hx).trans_lt (by norm_num)
  have out7 := exclude_second (A := cloud x 9) (B := cloud x 2)
    (C := cloud x 7) (I := cloud x 8) (T := cloud x 6)
    ⟨(Bracket.read_sound (b := (9, 2, 8)) (sg := true) h6 (by decide +kernel)), (Bracket.read_sound (b := (2, 7, 8)) (sg := true) h6 (by decide +kernel)), (Bracket.read_sound (b := (7, 9, 8)) (sg := true) h6 (by decide +kernel))⟩ (Bracket.read_sound (b := (9, 2, 6)) (sg := true) h6 (by decide +kernel)) (Bracket.read_sound (b := (2, 7, 6)) (sg := true) h6 (by decide +kernel))
    (p.nonzero (by decide : (7 : Fin 10) ≠ 9) (by decide : (9 : Fin 10) ≠ 6) (by decide : (7 : Fin 10) ≠ 6)) bound7 (Heilbronn.min_sub p.minArea ![(cloud x 9), (cloud x 2), (cloud x 7), (cloud x 8), (cloud x 6)] ![9, 2, 7, 8, 6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
  have h7 : AllHold (SFact.Holds (physicalPoint x)) C1mSigns7 := by
    intro f hf
    rcases List.mem_cons.mp (show f ∈ ((6, 7, 9), false) :: C1mSigns6 from hf) with rfl | hf
    · exact Bracket.fact_intro (7, 9, 6) false out7
    · exact h6 f hf
  have h8 := applyTrace_sound (steps := C1mPlucker8) (done := C1mSigns8) h7 (by decide +kernel)
  exact h8

def C1pSigns1 : List SFact := ((2, 6, 9), true) :: initialC1p

def C1pSigns2 : List SFact := ((2, 7, 9), true) :: C1pSigns1

def C1pSigns3 : List SFact := ((2, 8, 9), true) :: C1pSigns2

def C1pPlucker4 : List (Plucker × SFact) := [
  ⟨⟨0, 1, 3, 5, 7⟩, ((0, 5, 7), false)⟩,
  ⟨⟨0, 1, 3, 5, 8⟩, ((0, 5, 8), false)⟩,
  ⟨⟨0, 1, 3, 6, 7⟩, ((0, 6, 7), false)⟩,
  ⟨⟨0, 1, 3, 6, 8⟩, ((0, 6, 8), false)⟩,
  ⟨⟨1, 0, 3, 7, 9⟩, ((1, 7, 9), true)⟩,
  ⟨⟨1, 0, 3, 8, 9⟩, ((1, 8, 9), true)⟩,
  ⟨⟨3, 0, 1, 5, 9⟩, ((3, 5, 9), false)⟩,
  ⟨⟨4, 1, 2, 5, 7⟩, ((4, 5, 7), true)⟩,
  ⟨⟨4, 1, 2, 5, 8⟩, ((4, 5, 8), true)⟩,
  ⟨⟨4, 1, 2, 5, 9⟩, ((4, 5, 9), false)⟩,
  ⟨⟨4, 1, 3, 6, 9⟩, ((4, 6, 9), false)⟩,
  ⟨⟨6, 1, 2, 5, 9⟩, ((5, 6, 9), true)⟩,
  ⟨⟨7, 0, 1, 5, 8⟩, ((5, 7, 8), true)⟩
]

def C1pSigns4 : List SFact := ((5, 7, 8), true) :: ((5, 6, 9), true) :: ((4, 6, 9), false) :: ((4, 5, 9), false) :: ((4, 5, 8), true) :: ((4, 5, 7), true) :: ((3, 5, 9), false) :: ((1, 8, 9), true) :: ((1, 7, 9), true) :: ((0, 6, 8), false) :: ((0, 6, 7), false) :: ((0, 5, 8), false) :: ((0, 5, 7), false) :: C1pSigns3

def finalC1p : List SFact := C1pSigns4

theorem traceC1p {x : ℕ → ℝ} (p : Placement true x) (hx : Box true x)
    (h0 : AllHold (SFact.Holds (physicalPoint x)) initialC1p) :
    AllHold (SFact.Holds (physicalPoint x)) finalC1p := by
  have e1 : sarea (cloud x 9) (cloud x 0) (cloud x 2) = (sarea (cloud x 0) (cloud x 2) (cloud x 9)) := by unfold sarea; ring
  have bound1 : sarea (cloud x 9) (cloud x 0) (cloud x 2) < 347 / 500 := by
    rw [e1]
    exact (upper1_OCR hx).trans_lt (by norm_num)
  have out1 := exclude_second (A := cloud x 9) (B := cloud x 0)
    (C := cloud x 2) (I := cloud x 5) (T := cloud x 6)
    ⟨(Bracket.read_sound (b := (9, 0, 5)) (sg := true) h0 (by decide +kernel)), (Bracket.read_sound (b := (0, 2, 5)) (sg := true) h0 (by decide +kernel)), (Bracket.read_sound (b := (2, 9, 5)) (sg := true) h0 (by decide +kernel))⟩ (Bracket.read_sound (b := (9, 0, 6)) (sg := true) h0 (by decide +kernel)) (Bracket.read_sound (b := (0, 2, 6)) (sg := true) h0 (by decide +kernel))
    (p.nonzero (by decide : (2 : Fin 10) ≠ 9) (by decide : (9 : Fin 10) ≠ 6) (by decide : (2 : Fin 10) ≠ 6)) bound1 (Heilbronn.min_sub p.minArea ![(cloud x 9), (cloud x 0), (cloud x 2), (cloud x 5), (cloud x 6)] ![9, 0, 2, 5, 6] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
  have h1 : AllHold (SFact.Holds (physicalPoint x)) C1pSigns1 := by
    intro f hf
    rcases List.mem_cons.mp (show f ∈ ((2, 6, 9), true) :: initialC1p from hf) with rfl | hf
    · exact Bracket.fact_intro (2, 9, 6) false out1
    · exact h0 f hf
  have e2 : sarea (cloud x 9) (cloud x 0) (cloud x 2) = (sarea (cloud x 0) (cloud x 2) (cloud x 9)) := by unfold sarea; ring
  have bound2 : sarea (cloud x 9) (cloud x 0) (cloud x 2) < 347 / 500 := by
    rw [e2]
    exact (upper1_OCR hx).trans_lt (by norm_num)
  have out2 := exclude_second (A := cloud x 9) (B := cloud x 0)
    (C := cloud x 2) (I := cloud x 5) (T := cloud x 7)
    ⟨(Bracket.read_sound (b := (9, 0, 5)) (sg := true) h1 (by decide +kernel)), (Bracket.read_sound (b := (0, 2, 5)) (sg := true) h1 (by decide +kernel)), (Bracket.read_sound (b := (2, 9, 5)) (sg := true) h1 (by decide +kernel))⟩ (Bracket.read_sound (b := (9, 0, 7)) (sg := true) h1 (by decide +kernel)) (Bracket.read_sound (b := (0, 2, 7)) (sg := true) h1 (by decide +kernel))
    (p.nonzero (by decide : (2 : Fin 10) ≠ 9) (by decide : (9 : Fin 10) ≠ 7) (by decide : (2 : Fin 10) ≠ 7)) bound2 (Heilbronn.min_sub p.minArea ![(cloud x 9), (cloud x 0), (cloud x 2), (cloud x 5), (cloud x 7)] ![9, 0, 2, 5, 7] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
  have h2 : AllHold (SFact.Holds (physicalPoint x)) C1pSigns2 := by
    intro f hf
    rcases List.mem_cons.mp (show f ∈ ((2, 7, 9), true) :: C1pSigns1 from hf) with rfl | hf
    · exact Bracket.fact_intro (2, 9, 7) false out2
    · exact h1 f hf
  have e3 : sarea (cloud x 9) (cloud x 0) (cloud x 2) = (sarea (cloud x 0) (cloud x 2) (cloud x 9)) := by unfold sarea; ring
  have bound3 : sarea (cloud x 9) (cloud x 0) (cloud x 2) < 347 / 500 := by
    rw [e3]
    exact (upper1_OCR hx).trans_lt (by norm_num)
  have out3 := exclude_second (A := cloud x 9) (B := cloud x 0)
    (C := cloud x 2) (I := cloud x 5) (T := cloud x 8)
    ⟨(Bracket.read_sound (b := (9, 0, 5)) (sg := true) h2 (by decide +kernel)), (Bracket.read_sound (b := (0, 2, 5)) (sg := true) h2 (by decide +kernel)), (Bracket.read_sound (b := (2, 9, 5)) (sg := true) h2 (by decide +kernel))⟩ (Bracket.read_sound (b := (9, 0, 8)) (sg := true) h2 (by decide +kernel)) (Bracket.read_sound (b := (0, 2, 8)) (sg := true) h2 (by decide +kernel))
    (p.nonzero (by decide : (2 : Fin 10) ≠ 9) (by decide : (9 : Fin 10) ≠ 8) (by decide : (2 : Fin 10) ≠ 8)) bound3 (Heilbronn.min_sub p.minArea ![(cloud x 9), (cloud x 0), (cloud x 2), (cloud x 5), (cloud x 8)] ![9, 0, 2, 5, 8] (by decide) (by decide) (by intro i; fin_cases i <;> rfl))
  have h3 : AllHold (SFact.Holds (physicalPoint x)) C1pSigns3 := by
    intro f hf
    rcases List.mem_cons.mp (show f ∈ ((2, 8, 9), true) :: C1pSigns2 from hf) with rfl | hf
    · exact Bracket.fact_intro (2, 9, 8) false out3
    · exact h2 f hf
  have h4 := applyTrace_sound (steps := C1pPlucker4) (done := C1pSigns4) h3 (by decide +kernel)
  exact h4

end Heilbronn.Ten.OneCorner.SidePairOppositeCentral
