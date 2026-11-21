#!/usr/bin/env python3
"""Transcribe the ten initial signed determinant tables for the opposite-side upper placements."""

import json
from port_n10_two_lower_side import ROOT, args, bracket, fact, flag, get, write

SOURCE = ROOT / "n10/hand/N6_IIRL_TABLES"
TARGET = ROOT / "Heilbronn/Ten/SixBoundary/OppositeCaps/UpperSigns"
NS = "Heilbronn.Ten.SixBoundary.OppositeCaps"
HULL = "ABCREFSH"
GENERATED = """module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.Upper
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Signs

/-! The signed determinant data for the @PAIR@ crossing. -/

@[expose] public section

noncomputable section
namespace @NS@.UpperSigns.@NAME@

open EightBoundary Cover SignTrace
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open TwoLowerSide (vertices)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

def base : List SFact :=
  [@DATA@]

theorem base_holds (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) @FIRST@ @SECOND@) : AllHold (SFact.Holds W) base := by
  have h0 := p.upper_in_radial_octagon 0 p.upperP
  have h1 := p.upper_in_radial_octagon 1 p.upperQ
  obtain ⟨hc0,hc1⟩ := hc.in_hull h0 h1 (T := {@HULL@}) (by simp) (by simp) (by simp) (by simp)
@CHORDS@
  simp only [AllHold,base,List.forall_mem_cons]
  exact ⟨@FACTS@,List.forall_mem_nil _⟩

end @NS@.UpperSigns.@NAME@
"""


def parity(seq):
    return (-1)**sum(x > y for j,x in enumerate(seq) for y in seq[j+1:])


def hull_orientation(word):
    if len(set(word)) < 3:
        return 0
    return parity([HULL.index(w) for w in word])


def source_data(path):
    return json.loads(next(line for line in path.read_text().splitlines()
                          if line.startswith('["base",')))[1]


def halfplane_proof(word, vertex):
    a,b = word
    if vertex == a:
        return "rw [sarea_self₁₃]"
    if vertex == b:
        return "rw [sarea_self₂₃]"
    assert hull_orientation(word+vertex) > 0
    i,j,k = map(HULL.index,word+vertex)
    le1,le2 = (j-i)%8,(k-i)%8
    return (f"exact (show 0 < sarea (V {i}) (V {j}) (V {k}) from "
            f"p.cyclic_area_pos {i} (j := {le1}) (k := {le2}) (by decide) (by decide)).le")


def chord_holds(edge, x, hull):
    i,j = map(HULL.index,edge)
    idx = "0" if x == "P" else "1"
    assert all(hull_orientation(edge+c) >= 0 for c in hull)
    side = "\n".join("    · "+halfplane_proof(edge,c) for c in hull)
    return f"""  have h{edge}{x} : 0 < sarea (V {i}) (V {j}) (X {idx}) := by
    apply lt_of_le_of_ne _ (p.chord_ne (i := {i}) (j := {j}) (by decide) {idx}).symm
    apply sarea_nonneg_of_hull hc{idx}
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
{side}
"""


def render(path):
    name = path.name
    x,y = name.split("_")
    i,j = (HULL.index(word[0]) for word in (x,y))
    assert i < j and len(set(x+y)) == 4
    arc = x+y
    geom = source_data(path/"domain.md")
    hull_edges = {HULL[k]+HULL[(k+1)%8]:k for k in range(8)}
    upper = {"HC":"1","CE":"2.1","EF":"2.2.1","FH":"2.2.2"}
    rows = []
    proofs = []
    chords = []
    for w,sg in geom.items():
        rows.append(fact(w,sg > 0))
        free = [ch for ch in w if ch in "PQ"]
        if len(free) == 0:
            word = "".join(sorted(w,key=HULL.index))
            points = " ".join(str(HULL.index(c)) for c in word)
            assert get(geom,word) > 0
            proof = f"p.convex {points} (by decide) (by decide)"
            converted = True
        elif len(free) == 2:
            q = next(ch for ch in w if ch not in "PQ")
            v = HULL.index(q)
            word = "PQ"+q
            converted = get(geom,word) > 0
            assert converted == (v <= i or v > j)
            if converted:
                proof = f"lineWord_true.mp ((hc.signs {v}).trans (by decide))"
            else:
                proof = f"(lineWord_false (p.line_ne {v})).mp ((hc.signs {v}).trans (by decide))"
        else:
            q = free[0]
            edge = "".join(ch for ch in w if ch != q)
            if get(geom,edge+q) < 0:
                edge = edge[::-1]
            word = edge+q
            converted = True
            assert get(geom,word) > 0
            if edge in upper:
                proof = "p.upper"+q+"."+upper[edge]
            elif edge in hull_edges:
                proof = f"h{int(q=='Q')} {hull_edges[edge]}"
            else:
                chords.append(chord_holds(edge,q,arc))
                proof = "h"+edge+q
        proofs.append(f"Bracket.fact_intro {bracket(word)} {flag(converted)} ({proof})")
    replacements = {
        "PAIR":x+"/"+y,"NS":NS,"NAME":name,"DATA":",\n    ".join(rows),
        "FIRST":str(i),"SECOND":str(j),
        "HULL":", ".join(f"V {HULL.index(v)}" for v in arc),
        "CHORDS":"".join(chords).rstrip(),"FACTS":",\n    ".join(proofs),
    }
    out = GENERATED
    for k,value in replacements.items():
        out = out.replace("@"+k+"@",value)
    return out


def main():
    TARGET.mkdir(exist_ok=True)
    for source in sorted(SOURCE.iterdir()):
        if source.is_dir():
            write(TARGET/(source.name.replace("_","")+".lean"),render(source))


if __name__ == "__main__":
    main()
