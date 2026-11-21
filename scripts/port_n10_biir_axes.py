#!/usr/bin/env python3
"""Prove the projected gaps and projected-clearance factors of a BIIR crossing."""

from fractions import Fraction

from port_n10_biir_areas import rat, flag, RegionGeometry
from port_n10_biir_signs import HULL, EDGES
from audit_n6_biir_core import ARC_DIRECTIONS, CONTACT_AXES, DOMAINS, S


def axis_geometry(stage, source):
    signs = stage["signs"]
    edges, = [edges for edges, arc in DOMAINS.items()
              if all(RegionGeometry.sign(signs,p+'QR')==RegionGeometry.sign(arc,p+'QR') for p in HULL)]
    assert RegionGeometry.sign(signs,edges[0][0]+'QR') == 1
    u,v = map(EDGES.index,edges)
    direction = ARC_DIRECTIONS[edges]
    bU,eU,cL = source.box[1][1],source.box[3][1],source.box[2][0]
    geometric = {('AB','SE',0):(4*S/eU,'1'),('AB','FH',1):(S/bU,'2.1'),
                 ('CS','EF',1):(S/(1-cL),'2.2.1'),('CS','FH',1):(S/(1-cL),'2.2.1'),
                 ('SE','FH',0):(S/eU,'2.2.2'),('SE','HA',0):(Fraction(71,100),None)}

    def endpoint(vertex,axis,upper):
        i = CONTACT_AXES[vertex][axis]
        return source.box[i][upper] if isinstance(i,int) else int(i)

    return edges,u,v,direction,geometric,endpoint


def projected_premise(name, stage, source, read_box, area_bound):
    edges,u,v,direction,geometric,endpoint = axis_geometry(stage,source)
    definitions = [f"""  have hcross := crossing_of_signs hs (u := {u}) (v := {v}) (by decide)
    (by intro i; fin_cases i <;> decide +kernel)"""]
    used_gaps = {}
    coords = ["((X 2).1-(X 1).1)","((X 2).2-(X 1).2)"]

    def positive_gap(axis):
        if axis in used_gaps:
            return used_gaps[axis]
        direction_bool = flag(direction[axis]>0)
        before,after = edges if direction[axis]>0 else edges[::-1]
        boxed = min(endpoint(p,axis,False) for p in after)-max(endpoint(p,axis,True) for p in before)
        known,field = geometric.get((*edges,axis),(0,None))
        gap = max(boxed,known)
        tag = 'xy'[axis]
        projection = f"projectedGap (hull a h b c e f X) {u} {v} .{tag} {direction_bool} {rat(gap)}"
        if gap == 0:
            body = f"S.projection_order (by decide +kernel)"
        elif gap == boxed:
            clauses = [(p,True) for p in before] + [(p,False) for p in after]
            inequalities = []
            for n,(vertex,upper) in enumerate(clauses):
                point = CONTACT_AXES[vertex][axis]
                if not isinstance(point,int):
                    continue
                inequality = f"ha{tag}{n}"
                inequalities.append(inequality)
                expr = physical_name(point)
                value = endpoint(vertex,axis,upper)
                bound = f"{expr} ≤ {rat(value)}" if upper else f"{rat(value)} ≤ {expr}"
                definitions.append(f"  have {inequality} : {bound} := {read_box(point,'upper' if upper else 'lower')}")
            body = f"""by
    norm_num [projectedGap,Axis.coordinate,hull,hullLabel,cloud,max_def,min_def]
    split_ifs <;> linarith only [{','.join(inequalities)}]"""
        else:
            definitions.append("  obtain ⟨ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors")
            definitions.append("  obtain ⟨hj,hk,_⟩ := S.right_location")
            definitions.append("  obtain ⟨hx,hx1,hy,hy1⟩ := S.free_open 3")
            if field:
                hside_params = ' '.join(read_box(j,side) for j,side in [(1,'upper'),(3,'upper'),(2,'lower')])
                definitions.append(f"  have hSide := (S.side_gaps {hside_params}).{field}")
            else:
                definitions.append("  have hSide := S.right_abscissa")
            body = """by
    norm_num [projectedGap,Axis.coordinate,hull,hullLabel,cloud,max_def,min_def]
    split_ifs <;> linarith only [ha,hah,hh,hb,hbc,hc,hae,heh,hbf,hfc,hj,hk,hx,hx1,hy,hy1,hSide]"""
        definitions.append(f"  have hproj{tag} : {projection} := {body}")
        definitions.append(f"  have hdir{tag} := S.axis_gap hcross .{tag} (by norm_num) hproj{tag}")
        definitions.append(f"  norm_num [Axis.delta,Axis.other,Axis.coordinate] at hdir{tag}")
        used_gaps[axis] = gap
        return gap

    prefix = 'biir_core_axis_'
    suffix = name[len(prefix):]
    if not suffix.startswith('clear_'):
        tag = suffix[0]
        axis = 'xy'.index(tag)
        gap = positive_gap(axis)
        expressions = [f"hdir{tag}"]
        if len(suffix)>1:
            expr = coords[1-axis]
            inequality = 'neg_abs_le' if suffix[-1]=='p' else 'le_abs_self'
            definitions.append(f"  have hside := mul_le_mul_of_nonneg_left ({inequality} {expr}) (by norm_num : (0:ℝ) ≤ {rat(gap)})")
            expressions.append('hside')
        elif gap:
            expressions.append(f"mul_nonneg (by norm_num : (0:ℝ) ≤ {rat(gap)}) (abs_nonneg {coords[1-axis]})")
        return '\n'.join(definitions)+f"\n  norm_num [IntervalCertificate.Polynomial.eval,physical]\n  linarith only [{','.join(expressions)}]"

    p,q = suffix[-2:]
    area_names = [RegionGeometry.key(vertex+'QR') for vertex in (p,q)]
    definitions += [area_bound(word,'lo',stage,source,f"harea{n}") for n,word in enumerate(area_names)]
    for axis in range(2):
        other = 1-axis
        sign = 1 if axis==0 else -1
        tag = 'xy'[axis]
        coeff = [str(CONTACT_AXES[v][other]) if isinstance(CONTACT_AXES[v][other],str) else
                 physical_name(CONTACT_AXES[v][other]) for v in (p,q)]
        expr = f"({coeff[0]}-{coeff[1]})" if sign>0 else f"({coeff[1]}-{coeff[0]})"
        if all(c in ('0','1') for c in coeff):
            expr = f"({expr} : ℝ)"
        pol = (p,q) if sign>0 else (q,p)
        lower = endpoint(pol[0],other,False)-endpoint(pol[1],other,True)
        upper = endpoint(pol[0],other,True)-endpoint(pol[1],other,False)

        def coefficient_side(up):
            vertex_pairs = [(pol[0],up),(pol[1],not up)]
            hp = []
            for n,(vertex,side) in enumerate(vertex_pairs):
                coord = CONTACT_AXES[vertex][other]
                if isinstance(coord,int):
                    label = f"hbound{tag}{int(up)}{n}"
                    hp.append(label)
                    val = endpoint(vertex,other,side)
                    real = physical_name(coord)
                    inequality = f"{real} ≤ {rat(val)}" if side else f"{rat(val)} ≤ {real}"
                    definitions.append(f"  have {label} : {inequality} := {read_box(coord,'upper' if side else 'lower')}")
            return f"by linarith only [{', '.join(hp)}]" if hp else 'by norm_num'

        if direction[axis]:
            gap = positive_gap(axis)
            nonneg = f"hdir{tag}"
            if gap:
                nonneg += f",mul_nonneg (by norm_num : (0:ℝ) ≤ {rat(gap)}) (abs_nonneg {coords[other]})"
            sign = f"0 ≤ {coords[axis]}" if direction[axis]>0 else f"{coords[axis]} ≤ 0"
            definitions.append(f"  have hsign{tag} : {sign} := by linarith only [{nonneg}]")
            if direction[axis]>0:
                definitions.append(f"  have hupper{tag} : {expr} ≤ {rat(upper)} := {coefficient_side(True)}")
                definitions.append(f"  have ht{tag} := mul_le_mul_of_nonneg_right hupper{tag} hsign{tag}")
            else:
                definitions.append(f"  have hlower{tag} : {rat(lower)} ≤ {expr} := {coefficient_side(False)}")
                definitions.append(f"  have ht{tag} := mul_le_mul_of_nonpos_right hlower{tag} hsign{tag}")
        elif lower==upper:
            definitions.append(f"  have hlower{tag} : {rat(lower)} ≤ {expr} := {coefficient_side(False)}")
            definitions.append(f"  have hupper{tag} : {expr} ≤ {rat(upper)} := {coefficient_side(True)}")
            definitions.append(f"  have ht{tag} := congrArg (fun z : ℝ => z*{coords[axis]}) (le_antisymm hupper{tag} hlower{tag})")
        else:
            gap = positive_gap(other)
            assert gap >= Fraction(1,3)
            definitions.append(f"  have hlower{tag} : {rat(lower)} ≤ {expr} := {coefficient_side(False)}")
            definitions.append(f"  have hupper{tag} : {expr} ≤ {rat(upper)} := {coefficient_side(True)}")
            definitions.append(f"  have ht{tag} := centered_product_upper hlower{tag} hupper{tag} (by norm_num) hdir{'xy'[other]}")
    definitions += ["  norm_num [IntervalCertificate.Polynomial.eval,physical] at htx hty ⊢",
                    "  nlinarith only [harea0,harea1,htx,hty]"]
    return '\n'.join(definitions)


def physical_name(i):
    return {0:'a',1:'b',2:'c',3:'e',4:'f',5:'h',12:'(X 3).1',13:'(X 3).2'}[i]
