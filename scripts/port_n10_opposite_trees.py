#!/usr/bin/env python3
"""Check coverage of the printed sign and coordinate splits in the opposite-side tables."""

from port_n10_opposite_geometry import ROOT, TARGET, HULL, INDEX, LOWER_EDGES, closed_leaf_data, records, write
from port_n10_opposite_scalar import SCALAR_PROOFS, lean_cut, path_cuts, scalar_namespace
from port_n10_two_lower_side import bracket, flag, rational


def tree(rows, node="r", depth=1):
    label, tag, value, _ = rows[node]
    pad = "  " * depth
    if tag == "split":
        actual = "⟨"+",".join([*(str(INDEX[v]) for v in value),*(["by decide"]*3)])+"⟩"
        here = f".sign {actual}"
        branches = ("m","p")
    elif tag == "coordinate_split":
        axis, limit = value
        here = f".coord {axis} {rational(limit)}"
        branches = ("L","H")
    else:
        return pad+f'.terminal "{label}"'
    children = [tree(rows,node+child,depth+1).lstrip() if rows[node+child][1]
                not in ("split","coordinate_split") else "\n"+tree(rows,node+child,depth+2)
                for child in branches]
    return pad+here+f" ({children[0]}) ({children[1]})"


def known_sign(name, word, sg):
    return (f"(CaseTree.route_sign (t := tree) (name := \"{name}\") (test := {bracket(word)}) (sg := {flag(sg>0)}) "
            "hr hn hpath.1 (by decide +kernel))")


def known_cut(name, cut):
    return (f"(CaseTree.route_cut (t := tree) (name := \"{name}\") (cut := {lean_cut(cut)}) "
            "hr hn hpath.2 (by decide +kernel))")


def render(path, family, catalogue):
    domain = path.name.removesuffix("good").removesuffix("lowx").removesuffix("lowy")
    prefix = path.name.removeprefix(domain)
    case = path.name.replace("_","")
    ns = catalogue+"."+domain
    crossed = domain.split("_")
    mixed = family == "BIRL"
    if mixed and crossed[0] not in LOWER_EDGES:
        crossed.reverse()
    first, second = (HULL.index(edge[0]) for edge in crossed)
    placement = "MixedPlacement" if mixed else "UpperPlacement"
    imported = catalogue+"."+domain.replace("_","")
    closed = list(closed_leaf_data(path))
    scalar = [(name, {"stage": next(row[1:] for row in records(path/(name+".md")) if row[0]=="stage")}, None)
              for name in SCALAR_PROOFS.get((family,path.name), ())]
    rows = {row[0]: row for row in records(path/"tree.md")}
    routes = {name: (kind,value,scope) for name,kind,value,scope in rows.values()}
    sharp = [(name, value) for name,tag,_,value in rows.values()
             if tag == "geometry" and ["geometry", ["sharp_projected_birl"]] in records(path/(name+".md"))]
    assert not sharp or (prefix == "good" and len(sharp) == 1)
    region = {"good": ("(hx : b ≤ (X 0).1) (hy : a ≤ (X 0).2)","⟨p,⟨hx,hy⟩⟩"," hx hy"),
              "lowx": ("(hx : (X 0).1 ≤ b)","⟨p,hx⟩"," hx"),
              "lowy": ("(hx : b ≤ (X 0).1) (hy : (X 0).2 ≤ a)","⟨p,⟨hx,hy⟩⟩"," hx hy")}.get(prefix)
    imports = ["public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree"]
    imports.append("public import Heilbronn.Ten.SixBoundary.OppositeCaps."+
                   (f"{catalogue}.{case}Geometry" if closed else imported))
    imports.extend(f"public import Heilbronn.Ten.SixBoundary.OppositeCaps.{catalogue}.{case}{name.capitalize()}"
                   for name,*_ in scalar)
    closed.extend(scalar)
    if sharp:
        imports.append("public import Heilbronn.Ten.SixBoundary.OppositeCaps.SharpProjection")
    lines = ["module","",*imports,"",
             f"/-! The printed case splits for the {crossed[0]}/{crossed[1]} crossing. -/","",
             "@[expose] public section","","noncomputable section",
             f"namespace Heilbronn.Ten.SixBoundary.OppositeCaps.{ns}.Catalogue{prefix}","",
             "open Cover SignTrace","open TwoLowerSide (physical vertices)",
             "open Nine.SixBoundaryTwoSideUpper (octagonXY)","",
             "set_option maxHeartbeats 300000","set_option maxRecDepth 8192","",
             "def tree : CaseTree :=", tree(rows), "",
             "def closedLeaves : List String :=",
             "  ["+",".join(f'"{name}"' for name,*_ in closed+sharp)+"]","",
             "variable {a h b c e f : ℝ} {X : Fin 4 → Point}",
             'local notation "V" => octagonXY a h b c e f (X 2) (X 3)',
             'local notation "W" => vertices a h b c e f X',
             'local notation "z" => physical a h b c e f X',"",
             f"theorem reaches_residual (p : {placement} a h b c e f X)"]
    if closed or sharp:
        lines.append(f"    (hc : Crossings V (X 0) (X 1) {first} {second})")
    if region:
        lines.append("    "+region[0])
    lines += ["    : ∃ r ∈ tree.residual closedLeaves, r.path.Holds W z := by",
              "  refine tree.reaches_residual p.toPlacement closedLeaves ?_",
              "  intro r hr he hpath"]
    if not closed and not sharp:
        lines += ["  simp [closedLeaves] at he"]
    else:
        lines += ["  simp only [closedLeaves,List.mem_cons,List.not_mem_nil,or_false] at he"]
        if len(closed)+len(sharp)>1:
            lines.append("  rcases he with "+ " | ".join(["hn"]*(len(closed)+len(sharp))))
        else:
            lines.append("  have hn := he")
        marker = "  · " if len(closed)+len(sharp)>1 else "  "
        body = "    " if marker=="  · " else "  "
        for name,data,_ in closed:
            _,_,signs=data["stage"]
            args = " ".join(known_sign(name,word,sg) for word,sg in signs.items())
            _, scalar_module = scalar_namespace(path.name,name)
            is_scalar = any(name==s[0] for s in scalar)
            lemma = f"{scalar_module}.excluded" if is_scalar else f"{name}_excluded"
            scenario = region[1] if region and is_scalar else "p"
            cuts = " ".join(known_cut(name,cut) for cut in path_cuts(routes,name)) if is_scalar else ""
            lines += [marker+f"exact {lemma} {scenario} hc"+(" "+cuts if cuts else ""),body+f"  {args}"]
        for name,_ in sharp:
            lines += [marker+f"have ha := {known_sign(name,'APR',-1)}",
                      body+f"have hb := {known_sign(name,'BPS',1)}",
                      body+"have ha' : 0 < sarea (0,a) (X 2) (X 0) := by",
                      body+"  rw [sarea_swap₂₃]; exact neg_pos.mpr ha",
                      body+"have hb' : sarea (b,0) (X 3) (X 0) < 0 := by",
                      body+"  rw [sarea_swap₂₃]; exact neg_lt_zero.mpr hb",
                      body+"exact p.abef_projection_excluded hc ha' hb'",
                      body+f"  {known_sign(name,'CFQ',1)} {known_sign(name,'EHQ',1)} hx hy"]
    terminals = {name for name,tag,_,_ in rows.values() if tag not in ("split","coordinate_split")}
    if terminals == {name for name,*_ in closed+sharp}:
        lines += ["", f"theorem excluded (p : {placement} a h b c e f X)",
                  f"    (hc : Crossings V (X 0) (X 1) {first} {second})" +
                  (" "+region[0] if region else "") + " : False := by",
                  "  obtain ⟨r,hr,_⟩ := reaches_residual p hc" + (region[2] if region else ""),
                  "  have h : (tree.residual closedLeaves).length = 0 := by decide +kernel",
                  "  have he := List.length_eq_zero_iff.mp h", "  simp only [he,List.not_mem_nil] at hr"]
    lines += ["",f"end Heilbronn.Ten.SixBoundary.OppositeCaps.{ns}.Catalogue{prefix}",""]
    return "\n".join(lines)


def main():
    from sys import argv
    imports=[]
    for family in ("IIRL","BIRL"):
        catalogue = "UpperSigns" if family=="IIRL" else "MixedSigns"
        for path in sorted((ROOT/"n10/hand"/f"N6_{family}_TABLES").iterdir()):
            if not path.is_dir():
                continue
            stem = path.name.replace("_","")+"Catalogue"
            if len(argv)==1 or f"{family}/{path.name}" in argv[1:]:
                write(TARGET/catalogue/(stem+".lean"),render(path,family,catalogue))
            imports.append(f"public import Heilbronn.Ten.SixBoundary.OppositeCaps.{catalogue}.{stem}")
    write(TARGET/"Tables.lean","module\n\n"+"\n".join(imports)+"\n\n"
          "/-! The checked case splits for all opposite-side crossings. -/\n")


if __name__ == "__main__":
    main()
