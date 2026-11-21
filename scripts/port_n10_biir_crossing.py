#!/usr/bin/env python3
"""Transcribe a BIIR crossing, keeping the scalar chains used by each terminal."""

import argparse
import re

from port_n10_biir_areas import SOURCE, LABELS, Tables, write_area_stage
from port_n10_biir_deductions import write_deductions
from port_n10_biir_coordinates import render_coordinate_stage
from port_n10_biir_weights import write_weight_stage
from port_n10_biir_branch import write_branch


EXPORTED = re.compile(r"exported_hold\s+S hbox hs\s+\(⟨areaIndex \((\d+),(\d+),(\d+)\),(true|false),")


def required_endpoints(text):
    items = set()
    for i,j,k,lower in EXPORTED.findall(text):
        name = ''.join(LABELS[int(p)] for p in (i,j,k))
        items.add((name,'lo' if lower=='true' else 'hi'))
    # Each application of the theorem should use one literal endpoint.
    assert text.count('exported_hold') == len(EXPORTED.findall(text))
    return items


def write_crossing(edges):
    table = Tables(SOURCE / edges)
    for node,(kind,_,_) in table.tree.items():
        stages,weighted = table.node(node)
        for n,s in enumerate(stages):
            coordinate = s.get('coordinate')
            weights = weighted is not None and n == len(stages)-1
            ending = (s['area'] or {}).get('end') or s['terminal']
            if not (coordinate or weights or ending):
                continue
            proofs = []
            if coordinate:
                proofs.append(render_coordinate_stage(edges,node,n,table))
            if weights:
                proofs.append(write_weight_stage(edges,node,table))
            used = required_endpoints(''.join(proofs)) if proofs else None
            write_area_stage(edges,node,n,used,table)
            write_deductions(edges,node,n,table)
    write_branch(edges)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edges",nargs='+')
    for crossing in parser.parse_args().edges:
        write_crossing(crossing)
