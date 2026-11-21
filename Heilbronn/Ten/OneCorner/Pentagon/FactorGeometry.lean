module

public import Heilbronn.Ten.OneCorner.Pentagon.Occupancy

/-! Read the geometric premises of the local costs from the established signs. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace Cert.Expr
open Nine.QuadrilateralHull (ConvexQuad InQuad quadArea)

def hasSign (tb : List SFact) (t : Bracket) (sg : Bool) : Bool :=
  t.read tb == some sg

theorem hasSign_sound {w : ℕ → Point} {tb : List SFact} {t : Bracket} {sg : Bool}
    (ht : AllHold (SFact.Holds w) tb) (hs : hasSign tb t sg = true) : OrientHolds sg (t.eval w) :=
  Bracket.read_sound ht (beq_iff_eq.mp hs)

def labelsOK (is : List ℕ) : Bool :=
  is.all (fun j => decide (j < 10)) && decide is.Nodup

theorem labelsOK_sound {is : List ℕ} (h : labelsOK is = true) :
    (∀ j ∈ is, j < 10) ∧ is.Nodup := by
  simp only [labelsOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact h

def triangleInside (tb : List SFact) (t : Bracket) (sg : Bool) (r : ℕ) : Bool :=
  hasSign tb (t.1,t.2.1,r) sg && hasSign tb (t.2.1,t.2.2,r) sg && hasSign tb (t.2.2,t.1,r) sg

theorem triangleInside_sound {w : ℕ → Point} {tb : List SFact} {t : Bracket} {r : ℕ} {sg : Bool}
    (ht : AllHold (SFact.Holds w) tb) (hs : triangleInside tb t sg r = true) :
    InsideTriangle (w r) (w t.1) (w t.2.1) (w t.2.2) := by
  simp only [triangleInside,Bool.and_eq_true] at hs
  exact inTriangle_of_orient (hasSign_sound ht hs.1.1) (hasSign_sound ht hs.1.2) (hasSign_sound ht hs.2)

def insideEither (tb : List SFact) (t : Bracket) (r : ℕ) : Bool :=
  triangleInside tb t true r || triangleInside tb t false r

theorem insideEither_sound {w : ℕ → Point} {tb : List SFact} {t : Bracket} {r : ℕ}
    (ht : AllHold (SFact.Holds w) tb) (hs : insideEither tb t r = true) :
    InsideTriangle (w r) (w t.1) (w t.2.1) (w t.2.2) := by
  simp only [insideEither,Bool.or_eq_true] at hs
  rcases hs with h | h
  · exact triangleInside_sound ht h
  · exact triangleInside_sound ht h

def quadConvex (tb : List SFact) : QuadLabels → Bool
  | (a,b,c,d) =>
    hasSign tb (a,b,c) true && hasSign tb (b,c,d) true &&
      hasSign tb (c,d,a) true && hasSign tb (d,a,b) true

theorem quadConvex_sound {w : ℕ → Point} {tb : List SFact} {a b c d : ℕ}
    (ht : AllHold (SFact.Holds w) tb) (hs : quadConvex tb (a,b,c,d) = true) :
    ConvexQuad (w a) (w b) (w c) (w d) := by
  simp only [quadConvex,Bool.and_eq_true] at hs
  exact ⟨hasSign_sound ht hs.1.1.1,hasSign_sound ht hs.1.1.2,hasSign_sound ht hs.1.2,hasSign_sound ht hs.2⟩

def quadInside (tb : List SFact) (q : QuadLabels) (r : ℕ) : Bool :=
  let (a,b,c,d) := q
  hasSign tb (a,b,r) true && hasSign tb (b,c,r) true &&
    hasSign tb (c,d,r) true && hasSign tb (d,a,r) true

theorem quadInside_sound {w : ℕ → Point} {tb : List SFact} {a b c d r : ℕ}
    (ht : AllHold (SFact.Holds w) tb) (hs : quadInside tb (a,b,c,d) r = true) :
    InQuad (w r) (w a) (w b) (w c) (w d) := by
  simp only [quadInside,Bool.and_eq_true] at hs
  exact ⟨hasSign_sound ht hs.1.1.1,hasSign_sound ht hs.1.1.2,hasSign_sound ht hs.1.2,hasSign_sound ht hs.2⟩

def areaTriangleOK (tb : List SFact) (t : Bracket) (sg : Bool) (ps : List ℕ) : Bool :=
  labelsOK (t.1::t.2.1::t.2.2::ps) && decide (ps.length ≤ 3) &&
    hasSign tb t sg && ps.all (triangleInside tb t sg)

def areaQuadOK (tb : List SFact) (q : QuadLabels) (sg : Bool) (ps : List ℕ) : Bool :=
  let (a,b,c,d) := q
  let u := if sg then b else d
  let v := if sg then d else b
  labelsOK (a::u::c::v::ps) && decide (1 ≤ ps.length ∧ ps.length ≤ 3) &&
    quadConvex tb (a,u,c,v) && ps.all (quadInside tb (a,u,c,v))

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "z" => coordinates h c d f X Y Z P Q
local notation "V" => physicalPoint z

theorem LowerCore.triangle_checked (S : LowerCore h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {t : Bracket} {sg : Bool} {ps : List ℕ}
    (hf : areaTriangleOK tb t sg ps = true) :
    0 ≤ (Factor.expr (.triangle t sg ps)).eval (unitCoordinates z) := by
  rcases t with ⟨a,b,c⟩
  simp only [areaTriangleOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
  obtain ⟨⟨⟨hLab,hk⟩,hsg⟩,hIn⟩ := hf
  obtain ⟨hb,hn⟩ := labelsOK_sound hLab
  exact S.triangle_nonnegative a b c sg ps hk hb hn (hasSign_sound ht hsg)
    (fun j hj => triangleInside_sound ht (hIn j hj))

theorem LowerCore.quad_checked (S : LowerCore h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {q : QuadLabels} {sg : Bool} {ps : List ℕ}
    (hf : areaQuadOK tb q sg ps = true) :
    0 ≤ (Factor.expr (.quad q sg ps)).eval (unitCoordinates z) := by
  rcases q with ⟨a,b,c,d⟩
  simp only [areaQuadOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
  obtain ⟨⟨⟨hLab,hk⟩,hq⟩,hIn⟩ := hf
  obtain ⟨hb,hn⟩ := labelsOK_sound hLab
  exact S.quad_nonnegative a b c d sg ps hk hb hn (quadConvex_sound ht hq)
    (fun j hj => quadInside_sound ht (hIn j hj))

theorem Core.triangle_checked (S : Core h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {t : Bracket} {sg : Bool} {ps : List ℕ}
    (hf : areaTriangleOK tb t sg ps = true) :
    0 ≤ (Factor.expr (.triangle t sg ps)).eval (unitCoordinates z) :=
  S.lowerCore.triangle_checked ht hf

theorem Core.quad_checked (S : Core h c d f X Y Z P Q) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {q : QuadLabels} {sg : Bool} {ps : List ℕ}
    (hf : areaQuadOK tb q sg ps = true) :
    0 ≤ (Factor.expr (.quad q sg ps)).eval (unitCoordinates z) :=
  S.lowerCore.quad_checked ht hf


end
end Heilbronn.Ten.OneCorner.Pentagon
