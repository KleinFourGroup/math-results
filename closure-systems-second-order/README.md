# The number of closure systems: the second-order term

A Lean 4 + Mathlib proof of the following theorem.

**Theorem.** Let $N(n)$ be the number of families of subsets of an $n$-element set that are closed under pairwise intersection, and let $K=\binom{n}{\lfloor n/2\rfloor}$. Then
$$\log_2 N(n) = K + \Theta\!\left(\frac{K}{n}\right).$$
More precisely, there are an absolute constant $C>0$ and an $n_0$ such that for all $n\ge n_0$
$$K+\frac{K}{n+2}\ \le\ \log_2 N(n)\ \le\ K+\frac{CK}{n},$$
and the lower bound holds for every $n\ge2$.

The same order, $K+\Theta(K/n)$, holds for every count between Davis's lattice classes $a(n)$ ([OEIS A235604](https://oeis.org/A235604)) and $N(n)$. This includes closure systems (Moore families, [A102896](https://oeis.org/A102896)) and $T_1$ closure systems.

A write-up with a human-readable proof is in preparation; this README will link to it.

## What is proved

[`ClosureSystems/Main.lean`](ClosureSystems/Main.lean) is the file to read. It restates every main theorem with its full statement, and it repeats the definitions as `rfl` examples so that you can check what is proved without opening the other files. Each theorem there is a one-line reference to the development.

| Lean name (`ClosureSystems.…`) | Statement |
|---|---|
| `theta` | $\exists\, n_0, C>0$ such that for all $n\ge n_0$: $K+K/(n+2)\le\log_2 N(n)\le K+CK/n$ |
| `theta_lower` | for every $n\ge2$: $K+K/(n+2)\le\log_2 N(n)$ |
| `all_counts` | $\exists\, n_0, C>0$ such that for all $n\ge n_0$ and every integer $X$ with $a(n)\le X\le N(n)$: $K+K/(4n)\le\log_2X\le K+CK/n$ |
| `closure_systems` | the same for $M(n)$, the number of closure systems |
| `lattices`, `davis_lattices` | the same for $a(n)$, with $a(n)$ defined as orbits of $T_1$ closure systems, and with Davis's original definition |
| `lattices_lower` | for every $n\ge64$: $\log_2 a(n)\ge K+K/n-3K/n^2$ |
| `lower_coefficient` | for every $\varepsilon>0$, eventually $\log_2X\ge K+(1-\varepsilon)K/n$ for every integer $X\ge a(n)$ |
| `counts_ordered` | $a(n)\le L(n)\le M(n)\le N(n)$ |
| `davis_count` | `davisCount n = a n` for every $n$: the orbit definition agrees with Davis's |

### Reading the statements

- **The counts.**
  - `Davis.N n` counts **all** intersection-closed families `F : Finset (Finset (Fin n))`, meaning $X\cap Y\in F$ for all $X,Y\in F$. The empty family counts, and nothing (the full set, $\varnothing$, singletons) is required. So $N(0..4) = 2, 4, 14, 122, 4960$, as in [A102897](https://oeis.org/A102897).
  - `M n` additionally requires the full set. `L n` requires the full set, $\varnothing$ and every singleton.
  - `a n` is the number of orbits of the symmetric group on the $T_1$ closure systems.
  - `davisCount n` is the count exactly as D. M. Davis defined it ([arXiv:1311.6664](https://arxiv.org/abs/1311.6664)): relations $S\le T \iff \bigcup_{i\in S}X_i\subseteq\bigcup_{i\in T}X_i$ on subsets of $[n]$, over all proper families $X$, up to permutation. The definitions and a plain-language reading are at the top of the Davis section in [`T1Closure/ImplicationsA.lean`](ClosureSystems/T1Closure/ImplicationsA.lean).
- **Notation.** $K$ is `n.choose (n/2)` with floor division, cast to `ℝ`. $\log_2$ is `Real.logb 2`.
- **The constants.** $n_0$ and $C$ are existential. The proof makes them explicit, but they are enormous: the formal $n_0$ exceeds $2^{10000}$. So the asymptotic theorems say nothing about any $n$ one could compute; `theta_lower` and `lattices_lower` are the explicit finite statements.

## Trust

- `#print axioms` on every theorem in `Main.lean` reports exactly `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. The output of the last check is below.
- There is no `sorry`, and no proof uses `native_decide` or `#eval`.
- [`ClosureSystems/Checks.lean`](ClosureSystems/Checks.lean) holds sanity checks that compare the definitions with known small values, such as $N(2)=14$, $M(3)=61$, $a(4)=50$, and that evaluate finite identities used in the proof. These checks do use `native_decide`, so they trust the compiler. No theorem imports them.

```
$ lake env lean ClosureSystems/Main.lean
'ClosureSystems.davis_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClosureSystems.counts_ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClosureSystems.theta' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClosureSystems.theta_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClosureSystems.all_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClosureSystems.closure_systems' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClosureSystems.lattices' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClosureSystems.davis_lattices' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClosureSystems.lattices_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClosureSystems.lower_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [GitHub Actions workflow](../.github/workflows/closure-systems-second-order.yml) rebuilds the proof from scratch on every change and fails if any theorem in `Main.lean` reports another axiom.

## Building

You need [elan](https://github.com/leanprover/elan), the Lean version manager. It installs the toolchain pinned in `lean-toolchain` (Lean `v4.36.0-rc2`) by itself; Mathlib is pinned to the tag `v4.36.0-rc2` in `lake-manifest.json`.

```sh
cd closure-systems-second-order
lake exe cache get                          # download prebuilt Mathlib (several GB)
lake build                                  # compile the 184 modules of the proof
lake env lean ClosureSystems/Main.lean      # print the axioms
lake build ClosureSystems.Checks            # optional: the sanity checks
```

Lake compiles independent modules in parallel, one process per core. Some modules need a few GB of memory each, so on a machine with many cores and little RAM the parallel build can run out of memory.

## Layout

The development has 182 proof modules, about 30,000 lines. They follow the structure of the write-up:

| Part of the proof | Main modules |
|---|---|
| Definitions, orbit count, $a\le L\le M\le N$, Davis's definition | `T1Closure/*` |
| Exact reduction to the upper half, block factorization, odd $n$ from even $n$ | `G2Product` (`lemma0`), `BlockFactor`, `ThetaParity` |
| Lower-bound construction | `ThetaLower`, `G2Product` |
| Ranks below the middle | `LowerRankProduct`, `LowerRankFar`, `LowerNearRow`, `NonhubRow`, `SharpAdjacentRows`, `SharpGlobalTransfer` |
| Upper half outside the band | `SharpUpperHalf`, `PositiveSliceProjection`, `DisplacedUpperTail` |
| The band of height $\sqrt n$ | `SharpSquareRootBlock`, `CoarseBandSetup`, `Coarse*Pass`, `SharpFilledPool`, `BoxPacking`, `ThresholdRounding`, `SharpPoolGaps`, `AntichainCut`, `StarVariance` |
| Assembly | `ThetaGlobal`, `ThetaLattices`, `Main` |

The files come unchanged from the research repository in which the proof was developed, except that:
- the module prefix was renamed from `Research` to `ClosureSystems`;
- intermediate `#print axioms` commands were removed;
- the sanity checks were moved to `Checks.lean`.

The comments inside the files still refer to notes and scripts in that repository. The code is research-grade Lean, not Mathlib style.

## Provenance

This result and its Lean proof were obtained by an autonomous AI research workflow using a mixture of Claude (Anthropic) and GPT (OpenAI) models, under human supervision: the author chose the problem, set the research agendas and monitored the runs. The Lean check is the primary verification; the statements in [`Main.lean`](ClosureSystems/Main.lean) are what a reader needs to check.

## License

[Apache License 2.0](../LICENSE).
