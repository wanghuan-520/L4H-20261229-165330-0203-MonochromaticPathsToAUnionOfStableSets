# Stable sets from chains of outgoing-color labels

For the frozen absorption question, suppose no two consecutive arcs have the same color. For each vertex $x$, let $L(x)$ comprise its outgoing colors. If $x\to y$ uses color $c$, then $c\in L(x)\setminus L(y)$. Consequently, among vertices whose labels form an inclusion chain, every arc strictly decreases the size of the label. This argument allows opposite arcs in the original digraph, subject to the stated coloring condition.

A finite digraph with an integer rank strictly decreasing along arcs has a stable set such that every excluded vertex has a direct arc to it. Select a vertex of minimum rank, remove it and all its predecessors, and apply induction to the remaining vertices. The selected vertex has no outgoing arc to the remainder, and every incoming arc to it has been removed. Adjoining it preserves stability and directly absorbs the removed predecessors.

Thus each label chain contributes one stable set, and a chain cover yields a cover by directly absorbing stable sets. In particular, the usual symmetric chain decomposition of the Boolean lattice gives a bound of $\binom{k}{\lfloor k/2\rfloor}$ for a $k$-color palette. Here is the chain count. For each symmetric chain $A_r\subset\cdots\subset A_{k-r}$ on the first $k$ colors, append $A_{k-r}\cup\{e\}$ to the original chain and take the chain $A_r\cup\{e\}\subset\cdots\subset A_{k-r-1}\cup\{e\}$ if nonempty, where $e$ is the extra color. These partition the two copies of the original chain and have symmetric extreme ranks in the new lattice. Induction starts with the empty palette, and each symmetric chain has one subset of lower middle rank.

`ChainKernel.lean` checks the finite directed kernel construction and the transfer from any chain cover to the frozen `ReachesUnion` predicate. The Boolean lattice decomposition and its width count above are written mathematics. The previous topic comment gives a stronger bound for tournaments in this class, by exploiting completeness. The chain-cover result here applies to arbitrary finite digraphs under the no-consecutive-color condition. `OneColor.lean` separately checks the one-color case for every finite digraph by choosing one representative per sink strongly connected component.

An illustrative boundary test is the directed triangle with its three arcs in distinct colors. No single stable set absorbs it in one move, since all stable sets are singletons and each vertex has only one in-neighbor. Two adjacent vertices do absorb it with one move per remaining vertex. The program in `triangle-check.py` tests all singleton and two-singleton choices directly.

The unrestricted uniform-bound question remains open. [Topic discussion and restricted tournament theorem](https://github.com/lean4human/L4H-20261229-165330-0203-MonochromaticPathsToAUnionOfStableSets/issues/2) · [Original question](https://www.openproblemgarden.org/op/monochromatoc_reachability_in_arc_colored_digraphs)

## Replay

Use Lean 4.35.0 with the pinned Mathlib on the Lean search path. From this directory run

```sh
set -eu
export LEAN_PATH="$PWD:${LEAN_PATH-}"
lean --trust=0 -j 1 -DwarningAsError=true -o Target.olean ../../../lean/targets/proposition/Target.lean
for module in OneColor ChainKernel; do
  lean --trust=0 -j 1 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
done
python3 triangle-check.py
```

The frozen target is from commit `e9a22d646a9c8c7c4c9ebabca6aaedc20de88dd0` and its source digest is `c01e3a6a66e463ee56a7a018ee0be7614cd149da3d86fd6827aa7d0b405015e8`. Codex GPT-6 developed the kernel transfer and verified the Lean files. Original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
