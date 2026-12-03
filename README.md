# Ternary-Signed Block Factorization and Exact Enumeration of Double Occurrence Words by Pattern Recurrence Index (`arXiv:2612.00880`)

This repository contains a self-contained Lean 4 formalization and companion AMS LaTeX paper resolving **Conjecture 6.1** (equation (2)) and the **Section 7 fixed-index enumeration problem** of Tristan Cohen-Rider, Manda Riehl, and Kaelin Wang Hu, *Pattern Recurrence Indices of Double Occurrence Words* ([arXiv:2612.00880v1](https://arxiv.org/abs/2612.00880), December 1, 2026).

## Main Results

A *double occurrence word* (DOW) of size $n$ is a list $w$ over $\mathrm{Fin}\,n$ in which each symbol appears exactly twice, and $w$ is *leximin* if $w \le w.\mathrm{map}\,\sigma$ in lexicographic order for every symbol permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$. A single reduction deletes the two blocks of a nonempty repeat pattern ($u p v p z \to u v z$) or return pattern ($u p v p^R z \to u v z$). The *pattern recurrence index* $\mathrm{PI}(w)$ is the minimum length of a reduction sequence from $w$ to the empty word, and $a_{n, r}$ denotes the number of size-$n$ leximin DOWs with $\mathrm{PI}(w) = r$.

All definitions and proofs live in `Arxiv261200880.lean` (`7,597` lines, namespace `Arxiv261200880`, twenty Mathlib imports):

1. **Canonical bond-free ternary-signed factorization and twin-cloning invariance** (`leximin_factorization_equiv`, `pi_clonePlus`, `pi_cloneMinus`, `patternRecurrenceIndex_inflate`, `patternRecurrenceIndex_inflateFin`, `templatePI_eq_succ_min`): Every size-$n$ leximin DOW factors uniquely as the oriented block inflation of a bond-free ternary-signed leximin template $(S, \varepsilon) \in \mathcal{L}_k \times \{0, +, -\}^k$ with admissible block lengths $\ell_a$ summing to $n$ ($\ell_a = 1$ if $\varepsilon_a = 0$, $\ell_a \ge 2$ if $\varepsilon_a \in \{+, -\}$), and $\mathrm{PI}(w)$ depends only on $(S, \varepsilon)$. Maximal-reduction optimality (`maximal_reduction_optimal`) and the block-deletion recurrence follow directly.
2. **Sharp template-size bound and universal eventual polynomiality** (`template_size_le`, `countLeximinWithPI_eq_sum`, `countLeximinWithPI_eq_piPoly`, `two_pow_le_top_templateCount`, `eventually_polynomial_countLeximinWithPI`, `countLeximinWithPI_one`): A two-seam boundary injection proves $k \le 3r - 2$ for every bond-free index-$r$ template ($r \ge 1$), and an explicit $(3r - 2)$-block separated-chord family shows $c^{(r)}_{3r - 2, 3r - 2} \ge 2^{r - 1}$. Consequently, for every fixed $r \ge 1$ there exists a unique polynomial $P_r \in \mathbb{Q}[X]$ with $a_{n, r} = P_r(n)$ for all $n \ge 3r - 1$, exact degree $\deg P_r = 3r - 3$, and leading coefficient $\ge 2^{r - 1} / (3r - 3)! > 0$.
3. **Resolution of Conjecture 6.1 and ordinary generating function for $a_{n, 2}$** (`templatePI_eq_two_iff`, `countLeximinWithPI_two_binomial`, `countLeximinWithPI_two_small`, `arxiv_2612_00880`, `countLeximinWithPI_two_mul_three`, `piPoly_two_eq`, `countLeximinWithPI_two_genfun`): Complete classification of the $19 = 3 + 10 + 6$ skeletons and $275 = 19 + 120 + 136$ bond-free ternary-signed templates of index $2$ proves
   $$a_{n, 2} = \frac{7}{3} n^3 - 6 n^2 - \frac{7}{3} n + 10 \qquad (n \ge 3),$$
   with $a_{0, 2} = a_{1, 2} = 0$, $a_{2, 2} = 1$, and exact rational generating function $x^2 + 2 x^3 (6 + 3 x - 2 x^2) / (1 - x)^4$.

## Repository Layout

- `Arxiv261200880.lean` — complete Lean 4 development (`7,597` lines, zero `sorry`, zero `native_decide`, zero custom axioms, zero heartbeat overrides).
- `Challenge.lean`, `Solution.lean`, `comparator.json` — standalone challenge interface and kernel verification harness for the twelve comparator-verified theorems (`propext`, `Quot.sound`, `Classical.choice` only).
- `paper/arxiv_2612_00880.tex`, `paper/arxiv_2612_00880.pdf` — companion 18-page AMS LaTeX paper with line-level cross-references to `Arxiv261200880.lean`.
- `formalization.yaml` — machine-readable metadata and 18-statement alignment record (`v0.4` schema).
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — Lake package pinned to Lean and Mathlib `v4.35.0-rc2` (documentation build in `docbuild/`).
- `scripts/`, `test/` — source hygiene, `formalization.yaml` validation, and `comparator` verification scripts.

## Building and Verifying

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py Arxiv261200880.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
./scripts/verify-comparator.sh
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache License, Version 2.0 (`LICENSE`).
