#!/usr/bin/env python3
"""Assemble the BIIR tables for a crossing by replaying its determinant divisions."""

import argparse

from port_n10_biir_areas import DEST, NAMESPACE, SOURCE, Tables, rat
from port_n10_biir_coordinates import rational_box
from port_n10_biir_deductions import fact
from port_n10_biir_signs import EDGES, lean_bracket


def write_branch(edges):
    table = Tables(SOURCE / edges)
    domain = edges.replace('_','')
    namespace = f"{NAMESPACE}.AreaTables.{domain}"
    a,b = [EDGES.index(edge) for edge in edges.split('_')]
    imports, proofs = [], []

    def write_node(node):
        kind, pivot, _ = table.tree[node]
        stages, weighted = table.node(node)
        given = stages[0]["assign"]
        assumptions = [f"h{word}" for word in given]
        ref = " ".join(assumptions)
        branches = "".join(f"\n    (h{word} : SFact.Holds W ({fact(word,direction)}))"
                           for word,direction in given.items())
        body = f"""
private theorem excluded_{node} (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) {a} {b})
    (hb : Box.Holds {rational_box(stages[0]['box'])} phys){branches} : False := by
"""
        box = "hb"
        for n,stage in enumerate(stages):
            coordinate = stage.get('coordinate')
            finish = n == len(stages)-1 and kind not in ("split","coordinate_split")
            if not coordinate and not finish:
                continue
            assert stage["assign"] == given
            name = f"{node.capitalize()}Stage{n}"
            imports.append(f"{namespace}.{name}.Signs")
            box_parameter = f" {box}" if any(d[0] in ('box_sign','capacity','quad_capacity') and
                                              (d[0] != 'capacity' or len(d[2])<3) for d in stage['steps']) else ""
            appended = ", ".join(fact(w,d) for w,d in given.items())
            if given:
                given_holds = f"⟨{', '.join(assumptions)}, List.forall_mem_nil _⟩"
                body += f"""  have ha{n} : AllHold (SFact.Holds W) [{appended}] := by
    simp only [AllHold,List.forall_mem_cons]
    exact {given_holds}
  have ht{n} : AllHold (SFact.Holds W) {name}.Signs.holds0 := (root_signs S hc).append ha{n}
"""
            else:
                body += f"""  have ht{n} : AllHold (SFact.Holds W) {name}.Signs.holds0 := by
    simpa only [{name}.Signs.holds0,List.append_nil] using root_signs S hc
"""
            body += f"  have hs{n} := {name}.Signs.signs_hold S hc{box_parameter} ht{n}\n"
            if coordinate and not (finish and weighted):
                imports.append(f"{namespace}.{name}.Coordinates")
                if coordinate["contradiction"]:
                    assert kind == 'coordinate' and finish
                    body += f"  exact {name}.Coordinates.excluded S {box} hs{n}\n"
                else:
                    body += f"  have hb{n} := {name}.Coordinates.refined S {box} hs{n}\n"
                    box = f"hb{n}"
            elif finish:
                if weighted:
                    imports.append(f"{namespace}.{name}.Weights")
                root = name + (".Weights" if weighted else "")
                crossing = " hc" if (stage["terminal"] or [None])[0]=='biir_core_arc_cap' else ""
                body += f"  exact {root}.excluded S{crossing} {box} hs{n}\n"
        if kind == "split":
            bracket = lean_bracket(pivot)
            body += (f"  rcases sign_cases S {bracket} (by decide) (by decide) (by decide) (by decide)"
                     f" with h{pivot} | h{pivot}\n")
            for code,direction in [('m',-1),('p',1)]:
                child = node+code
                child_stages,_ = table.node(child)
                child_given = child_stages[0]["assign"]
                assert child_given == (given | {pivot:direction})
                write_node(child)
                tail = " ".join(f"h{word}" for word in child_given)
                body += f"  · exact excluded_{child} S hc {box} {tail}\n"
        if kind == 'coordinate_split':
            imports.append(f"{NAMESPACE}.BoxSplit")
            index,cut = pivot
            body += f"  rcases le_total (phys {index}) ({rat(cut)} : ℝ) with hL | hH\n"
            for side,restriction in [('L','upper'),('H','lower')]:
                child = node+side
                child_stages,_ = table.node(child)
                child_given = child_stages[0]['assign']
                assert child_given == given
                write_node(child)
                tail = ' '.join(f"h{word}" for word in child_given)
                body += (f"  · exact excluded_{child} S hc ({box}.restrict_{restriction} {index} {rat(cut)}"
                         f" (by decide +kernel) h{side}) {tail}\n")
        proofs.append(body)

    write_node('r')
    all_imports = "\n".join(f"public import {name}" for name in dict.fromkeys(imports))
    document = f"""module

{all_imports}

/-! The complete sign and coordinate division for the {edges.replace('_','/')} crossing. -/

@[expose] public section

noncomputable section
namespace {namespace}

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (valid)

set_option maxRecDepth 8192

variable {{a h b c e f : ℝ}} {{X : Fin 4 → Point}}
local notation "W" => pointAt a h b c e f X
local notation "V" => hull a h b c e f X
local notation "phys" => physical a h b c e f X

private theorem root_signs (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) {a} {b}) :
    AllHold (SFact.Holds W) (baseSigns ++ signs{domain}) :=
  (baseSigns_hold S).append (signs{domain}_hold S hc)

private theorem sign_cases (S : Setting a h b c e f X) (t : Bracket) (hv : valid t = true)
    (hab : t.1 ≠ t.2.1) (hbc : t.2.1 ≠ t.2.2) (hac : t.1 ≠ t.2.2) :
    SFact.Holds W (t.fact false) ∨ SFact.Holds W (t.fact true) := by
  simp only [valid,decide_eq_true_eq] at hv
  have hn : t.eval W ≠ 0 := S.domain.nonzero hv.1 hv.2.1 hv.2.2 hab hbc hac
  rcases lt_or_gt_of_ne hn with h | h
  · exact Or.inl (Bracket.fact_intro t false h)
  · exact Or.inr (Bracket.fact_intro t true h)
{''.join(proofs)}
theorem excluded (S : Setting a h b c e f X) (hc : Crosses V (X 1) (X 2) {a} {b}) : False :=
  excluded_r S hc S.coarse_box

end {namespace}
"""
    (DEST / domain / "Branches.lean").write_text(document)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edges")
    write_branch(parser.parse_args().edges)
