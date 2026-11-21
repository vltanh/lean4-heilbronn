#!/usr/bin/env python3
"""Record the strongest elementary upper bound for each octagon triangle."""

from itertools import combinations
from port_n10_top_three_five import HAND, labels, tuple_of
from check_n7_cdgh_line import triangle_upper

OUTPUT = HAND.parent.parent / "Heilbronn/Ten/SevenBoundary/SingleExterior/TriangleCeilings.lean"

EAR = dict(zip(
    map(labels, ("ABC", "ABH", "BCD", "CDE", "AGH", "FGH")),
    ("abc", "abh", "bcd", "cde", "agh", "fgh"),
))
LONG = dict(zip(
    map(labels, ("AEF", "CDH", "DGH", "ABE", "BEF", "CGH", "CDG", "ABF")),
    (".1", ".2.1", ".2.2.1", ".2.2.2.1", ".2.2.2.2.1", ".2.2.2.2.2.1",
     ".2.2.2.2.2.2.1", ".2.2.2.2.2.2.2"),
))
CAP = (
    ("ABCD", "Metric.bottom_area_lt S", True),
    ("BCDE", "lower_right_quad_lt S", True),
    ("CDEF", "Metric.right_area_lt S", True),
    ("DEFG", "upper_right_quad_lt S", True),
    ("EFGH", "S.top_cap_area", True),
    ("FGHA", "upper_left_quad_le S", False),
    ("GHAB", "Metric.left_area_lt S", True),
    ("HABC", "lower_left_quad_le S", False),
)
PROJECTION = (".1", ".2.1", ".2.2.1", ".2.2.2")


def proof(triple, bound):
    if triple in EAR:
        return f"exact (LongCaps.paired_costs S).{EAR[triple]}"
    if triple in LONG:
        return f"exact (LongCaps.areas S){LONG[triple]}.le"
    if triple in (labels("DEF"), labels("EFG")):
        return f"""have he := (S.ear_metrics).2.2.2 {triple[0]}
    change sarea (V {triple[0]}) (V {triple[1]}) (V {triple[2]}) ≤ 1-4*(93/1000) at he
    norm_num at he
    exact he"""
    for name, source, strict in CAP:
        quad = labels(name)
        if not set(triple) <= set(quad):
            continue
        a,b,c,d = quad
        candidates = list(combinations(quad,3))
        cyclic = next(t for t in candidates if set(t) == set(triple))
        source_bound = (744 if a % 2 == 0 else (837 if strict else 822649))
        denominator = 1000 if strict else 1000000
        if source_bound * bound.denominator != bound.numerator * denominator:
            continue
        i,j,k = cyclic
        row = f"""have hp := triangle_le_quad (convex_quad_of_cyclic S ![{a},{b},{c},{d}] (by decide +kernel))
    have hc := hp{PROJECTION[candidates.index(cyclic)]}
    change sarea (V {i}) (V {j}) (V {k}) ≤ 2*Nine.QuadrilateralHull.quadArea (V {a}) (V {b}) (V {c}) (V {d}) at hc
    have hq := {source}
    have hr : sarea (V {i}) (V {j}) (V {k}) = sarea (V {triple[0]}) (V {triple[1]}) (V {triple[2]}) := by
      unfold sarea
      ring
    rw [hr] at hc
    norm_num at hq ⊢
    linarith only [hc,hq]"""
        return row
    raise AssertionError((triple,bound))


def main():
    bounds = [(t,b) for t,b in sorted(triangle_upper().items()) if b < 1]
    blocks = ["""module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.TriangleBounds
public import Heilbronn.Ten.SevenBoundary.SingleExterior.LongCaps
public import Heilbronn.Ten.SignTrace

/-! The triangle upper bounds used by the five-chain factors. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.TriangleCeilings

open SameUpperCap (capHull)
open Cover SignTrace

def bounds : List ((Fin 8 × Fin 8 × Fin 8) × ℚ) := [
  """ + ",\n  ".join(f"({tuple_of(t)},{b.numerator}/{b.denominator})" for t,b in bounds) + """]

def cyclic (t u : Fin 8 × Fin 8 × Fin 8) : Bool :=
  t == u || t == (u.2.1,u.2.2,u.1) || t == (u.2.2,u.1,u.2.1)

def allowed (t : Fin 8 × Fin 8 × Fin 8) (b : ℚ) : Bool :=
  bounds.any (fun (u,c) => cyclic t u && decide (c ≤ b))

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "V" => (capHull a h b c d e f G)

theorem bounds_hold (S : Setting a h b c d e f G O P) (x : (Fin 8 × Fin 8 × Fin 8) × ℚ)
    (hx : x ∈ bounds) : sarea (V x.1.1) (V x.1.2.1) (V x.1.2.2) ≤ (x.2 : ℝ) := by
  simp only [bounds,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with """ + " | ".join("rfl" for _ in bounds) + "\n  all_goals norm_num"]
    blocks.extend("  · " + proof(t,b) for t,b in bounds)
    blocks.append("""
theorem area_le (S : Setting a h b c d e f G O P) {i j k : Fin 8} {q : ℚ}
    (h : allowed (i,j,k) q = true) : sarea (V i) (V j) (V k) ≤ (q : ℝ) := by
  obtain ⟨⟨⟨i₀,j₀,k₀⟩,u⟩,hx,he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq,cyclic,Bool.or_eq_true,beq_iff_eq] at he
  have hu : (u : ℝ) ≤ (q : ℝ) := by exact_mod_cast he.2
  let form (t : Fin 8 × Fin 8 × Fin 8) := sarea (V t.1) (V t.2.1) (V t.2.2)
  have hs : sarea (V i₀) (V j₀) (V k₀) ≤ (q : ℝ) := (bounds_hold S _ hx).trans hu
  change form (i,j,k) ≤ (q : ℝ)
  rcases he.1 with (ht | ht) | ht
  · rw [ht]
    exact hs
  · rw [ht]
    dsimp [form]
    rwa [sarea_cycle]
  · rw [ht]
    dsimp [form]
    rwa [sarea_cycle (V j₀) (V k₀) (V i₀),sarea_cycle (V i₀) (V j₀) (V k₀)]

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.TriangleCeilings
""")
    OUTPUT.write_text("\n".join(blocks))


if __name__ == "__main__":
    main()
