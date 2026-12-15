#!/usr/bin/env python3
"""Generate the final CRT block's kernel proof sources, without building them.

This is a source generator, not a certificate verifier. Generate into a new
directory, then explicitly stage the selected configuration for distributed
Lean verification. No production headline is registered by this script.
"""
import argparse
import hashlib
import json
from pathlib import Path

PREFIX = "PrimeComplete/A118478Certificate"
MODULE = PREFIX.replace("/", ".")
NS = MODULE + ".ThresholdTree"
FRONTIER = 8192
SUFFIX_LEAVES = 4096
EXPR = "IndexChecks block51Primes (2^183) block51Pre block51Post"
DATA_NAMES = ["block51_support", "block51_pre_valid",
              "block51_post_valid", "block51_depth"]


def make_plan(width, chunks_per_shard):
    if width not in (1, 2, 4):
        raise ValueError("unsupported chunk width")
    count = FRONTIER // width
    if chunks_per_shard < 1 or count % chunks_per_shard:
        raise ValueError("shard size must divide the number of chunks")
    chunks = [dict(module=f"Block51Chunk{i:04}", theorem=f"block51_chunk{i:04}",
                   lo=i*width, hi=(i+1)*width, children=[])
              for i in range(count)]
    layers = [chunks]
    children = chunks
    level = 0
    while len(children) > 8:
        if len(children) % 8:
            raise ValueError("nonuniform assembly fanout")
        parents = []
        for i in range(len(children)//8):
            group = children[8*i:8*(i+1)]
            parents.append(dict(module=f"Block51Layer{level}_{i:04}",
                theorem=f"block51_layer{level}_{i:04}", lo=group[0]["lo"],
                hi=group[-1]["hi"], children=[g["module"] for g in group]))
        layers.append(parents)
        children = parents
        level += 1
    root = dict(module="Block51Assembly", theorem="block51_indexed",
                lo=0, hi=FRONTIER, children=[g["module"] for g in children])
    shards = [dict(shard=i, modules=[x["module"] for x in chunks[j:j+chunks_per_shard]],
                   lo=chunks[j]["lo"], hi=chunks[j+chunks_per_shard-1]["hi"])
              for i, j in enumerate(range(0, count, chunks_per_shard))]
    plan = dict(width=width, frontier=FRONTIER, suffix_leaves=SUFFIX_LEAVES,
                total_leaves=FRONTIER*SUFFIX_LEAVES, layers=layers,
                root=root, shards=shards)
    validate(plan)
    return plan


def validate(plan):
    layers, root, shards = plan["layers"], plan["root"], plan["shards"]
    nodes = [n for layer in layers for n in layer] + [root]
    by_name = {n["module"]: n for n in nodes}
    if len(by_name) != len(nodes) or len({n["theorem"] for n in nodes}) != len(nodes):
        raise ValueError("duplicate module or declaration")

    def partition(intervals, lo, hi):
        cursor = lo
        for start, end in intervals:
            if start != cursor or end <= start:
                raise ValueError("overlap, gap or reversed interval")
            cursor = end
        if cursor != hi:
            raise ValueError("incomplete coverage")

    for layer in layers:
        partition([(n["lo"], n["hi"]) for n in layer], 0, FRONTIER)
    for parent in nodes[len(layers[0]):]:
        children = [by_name[c] for c in parent["children"]]
        widths = {c["hi"]-c["lo"] for c in children}
        if len(widths) != 1 or not 1 <= len(children) <= 8:
            raise ValueError("nonuniform child intervals")
        partition([(c["lo"], c["hi"]) for c in children], parent["lo"], parent["hi"])
    partition([(s["lo"], s["hi"]) for s in shards], 0, FRONTIER)
    if [m for s in shards for m in s["modules"]] != [n["module"] for n in layers[0]]:
        raise ValueError("inexact shard coverage")
    if sum(n["hi"]-n["lo"] for n in layers[0])*SUFFIX_LEAVES != 33554432:
        raise ValueError("unexpected leaf total")


def header(imports):
    return "".join(f"import {MODULE}.{m}\n" for m in imports) + f"\nnamespace {NS}\n\n"


def tail():
    return f"\nend {NS}\n"


def emit_chunk(node, width):
    return (header(["Block51Data"]) +
            "set_option maxRecDepth 8192 in\n"
            "set_option maxHeartbeats 160000000 in\n" +
            f"theorem {node['theorem']} : {EXPR} {node['lo']} {node['hi']} := by\n"
            f"  apply indexChecks_of_range (len := {width})\n"
            "  decide +kernel\n" + tail())


def emit_parent(node, lookup, root=False):
    children = [lookup[c] for c in node["children"]]
    lo, hi = node["lo"], node["hi"]
    count, span = len(children), children[0]["hi"]-children[0]["lo"]
    text = header(node["children"]) + "set_option maxHeartbeats 2000000 in\n"
    if root:
        text += (f"theorem {node['theorem']} : (2 : ℕ)^183 < A118478 51 := by\n"
                 "  apply indexed_range_exclusion block51_support block51_pre_valid block51_post_valid\n"
                 "  rw [block51_depth]\n")
    else:
        text += f"theorem {node['theorem']} : {EXPR} {lo} {hi} := by\n"
    text += (f"  change {EXPR} {lo} ({lo}+{count}*{span})\n"
             "  apply indexChecks_uniform\n"
             "  intro j hj\n"
             "  interval_cases j\n" +
             "".join(f"  · exact {c['theorem']}\n" for c in children))
    return text + tail()


def generate(plan, out):
    # Refuse to write over earlier generated proof sources.
    out.mkdir(parents=True, exist_ok=False)
    lookup = {n["module"]: n for layer in plan["layers"] for n in layer}
    names = DATA_NAMES.copy()
    sources = {}

    def write(path, content):
        dest = out / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        raw = content.encode("utf-8")
        with dest.open("xb") as file:
            file.write(raw)
        sources[path] = hashlib.sha256(raw).hexdigest()

    for i, layer in enumerate(plan["layers"]):
        for node in layer:
            write(f"{PREFIX}/{node['module']}.lean",
                  emit_chunk(node, plan["width"]) if i == 0
                  else emit_parent(node, lookup))
            names.append(node["theorem"])
    root = plan["root"]
    write(f"{PREFIX}/Block51Assembly.lean", emit_parent(root, lookup, root=True))
    names.append(root["theorem"])
    write("benchmarks/Block51Audit.lean",
          f"import {MODULE}.Block51Assembly\n\n" +
          "".join(f"#print axioms {NS}.{n}\n" for n in names))
    policy = dict(standard_axioms=["propext", "Classical.choice", "Quot.sound"],
                  packages={"root": {f"{NS}.{n}": [] for n in names}})
    write("benchmarks/block51_axiom_policy.json", json.dumps(policy, indent=2)+"\n")
    plan["source_sha256"] = sources
    plan["audited_declarations"] = len(names)
    (out / "block51-plan.json").write_text(json.dumps(plan, indent=2)+"\n")
    return len(sources)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--width", type=int, choices=(1,2,4), required=True)
    parser.add_argument("--chunks-per-shard", type=int, required=True)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    plan = make_plan(args.width, args.chunks_per_shard)
    if args.out:
        generate(plan, args.out)
    print(json.dumps(dict(width=args.width, leaves=plan["total_leaves"],
        chunks=len(plan["layers"][0]), layer_counts=[len(x) for x in plan["layers"]],
        shards=len(plan["shards"]), chunks_per_shard=args.chunks_per_shard,
        audit_count=4+sum(map(len,plan["layers"]))+1,
        generated=args.out is not None), indent=2))


if __name__ == "__main__":
    main()
