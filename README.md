# Global Markov property of quantum Gibbs states (Lean 4)

A self-contained, Palomar-ready Lean 4 formalization of **Theorems 1, 2, and 3** of
Isaac H. Kim, *Global Markov property of quantum Gibbs states*
([`hexagon:2612.03328v1`](https://hexagonmath.org/2612.03328v1), December 2026).

## Main Results (`Challenge.lean`)

All definitions and theorem statements in [`Challenge.lean`](Challenge.lean) depend
**only on Lean 4 and Mathlib** (≤ 300 lines, zero custom library imports):

| Paper result | Lean declaration | Statement |
|---|---|---|
| **Theorem 1** (`thm:cmi`) | `GlobalMarkov.gibbsState_conditionalMutualInformation_le` | $I(A : C \mid B)_\sigma \le M (1 + \beta J) |\partial A| \left(\frac{\beta J}{1 + \beta J}\right)^{c\,\mathrm{dist}(A, C)}$ |
| **Theorem 2** (`thm:arbitrary`) | `GlobalMarkov.conditionalMutualInformation_le_relativeEntropy_add` | $I(A : C \mid B)_\rho \le D(\rho \Vert \sigma) + M (1 + \beta J) |\partial A| \left(\frac{\beta J}{1 + \beta J}\right)^{c\,\mathrm{dist}(A, C)}$ |
| **Theorem 3** (`thm:med`) | `GlobalMarkov.med_freeEnergy_gap_le` | $F^\star - F^\star_{A:C|B} \le M (1 + \beta J) |\partial A| \left(\frac{\beta J}{1 + \beta J}\right)^{c\,\mathrm{dist}(A, C)}$ (for $\mathrm{dist}(A, C) > r_H$) |

Here $\Lambda = \prod_{k=1}^D ([a_k, b_k] \cap \mathbb{Z}) \subseteq \mathbb{Z}^D$ is a finite box with local Hilbert-space dimensions $1 \le \dim \mathcal{H}_x \le d$, $(A, B, C)$ is a tripartition of $\Lambda$, $H = \sum_Z h_Z$ is a local Hamiltonian with $\ell^1$-diameter $\le r_H \ge 1$ and on-site operator-norm budget $\sup_x \sum_{Z \ni x} \|h_Z\| \le J$, $\beta, J \ge 0$, $\sigma = e^{-\beta H}/\operatorname{Tr}(e^{-\beta H})$ is the Gibbs state, and $M, c > 0$ depend only on $(D, d, r_H)$.

## Mathematical Context, Literature & Research Audience

Quantum conditional mutual information $I(A : C \mid B)_\rho = S(\rho_{AB}) + S(\rho_{BC}) - S(\rho_B) - S(\rho_{ABC}) \ge 0$ (strong subadditivity, Lieb–Ruskai 1973) quantifies failure of the quantum Markov property and controls approximate recoverability via Petz-type recovery channels (Petz 1988; Hayden–Jozsa–Petz–Winter 2004; Fawzi–Renner 2015). While classical Gibbs states and quantum Gibbs states of commuting local Hamiltonians are exact Markov chains (Brown–Poulin 2012), establishing exponential decay of $I(A : C \mid B)_\sigma$ for **non-commuting** quantum lattice Hamiltonians at **all positive temperatures** in arbitrary spatial dimension $D$ has been a major open problem in quantum statistical mechanics and quantum information theory:

- **Thermal area laws:** Wolf–Verstraete–Hastings–Cirac (2008) established the mutual-information area law $I(A : BC)_\sigma \lesssim \beta J |\partial A|$ at all temperatures.
- **1D and high-temperature regimes:** Arbitrary-temperature CMI decay in 1D was proved by Kato–Brandão (2019) and sharpened by Kuwahara (2024, `arXiv:2407.05835`); in general dimensions $D$, global Markov bounds were previously proved above a critical temperature (Kuwahara–Kato–Brandão 2020/2025; Kato–Kuwahara 2025; Bakshi–Liu–Moitra–Tang 2025), and *local* Markov bounds were obtained at arbitrary temperature by Chen–Rouzé (2025, `arXiv:2504.02208`) and Yang (2026).
- **Variational free-energy bounds (MED):** Theorem 3 gives rigorous exponential accuracy guarantees for the Markov entropy decomposition (MED) relaxation (Poulin–Hastings 2011; Ferris–Poulin 2013; Scalet et al. 2025), bounding $F^\star - F^\star_{A:C|B}$ uniformly at all inverse temperatures $\beta \ge 0$.
- **Proof technique:** Kim's proof combines complex-strip Poisson–Hirschman interpolation (cf. Junge et al. 2018) with real-time unitary locality bounds in an ordered projective norm (cf. Haah–Hastings–Kothari–Low 2021), avoiding imaginary-time belief propagation altogether.
- **Research audience:** Mathematical physicists studying quantum spin systems and equilibrium statistical mechanics, quantum information theorists working on entropy inequalities and approximate quantum Markov chains, and quantum/classical algorithms researchers working on thermal state preparation and variational free-energy estimation.
- **Source note:** `hexagon:2612.03328v1` (`https://hexagonmath.org/2612.03328v1`) is a December 2026 preprint posted on the Hexagon Math preprint server (not yet archived on arXiv or published in a peer-reviewed journal). In the paper's *Note added*, Kim acknowledges concurrent independent results by Kuwahara & Nishikawa and by Yang.

## Proof Architecture & Provenance

- **`Challenge.lean`** — Self-contained Mathlib-only specification (3 intentional `sorry` placeholders for Theorems 1–3).
- **`Solution.lean`** — Identical public definitions plus a private equivalence bridge to `QICLean.ManyBody.Entropy.GibbsMarkov.GlobalMarkov`, proving all 3 theorems with zero `sorry`s and only Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- **`QICLean/`** — The 12 Global Markov proof modules originally authored by Maximilian Lutz and merged into [`LionSR/QICLean` (PR #1566, commit `9589affe`)](https://github.com/LionSR/QICLean/pull/1566), together with their minimal transitive Apache-2.0 dependency slice (107 foundational modules from `LionSR/QICLean`, by Sirui Lu, Erickson Tjoa, J. Ignacio Cirac, and contributors, `arXiv:2607.07857`), all ported to Lean `v4.37.1` `module` files:
  - `QICLean/Analysis/Complex/StripPoisson.lean` — strip Poisson–Hirschman bound, `x → 0⁺` derivative limit, `sinh` integral bounds, and monotone Picard–Gronwall inequality.
  - `QICLean/ManyBody/Sites/Lattice/IntegerBox.lean` — finite box geometry, $\ell^1$ distance, geodesic boundary, ball counting, crossing-term budget, and exponential sum decay.
  - `QICLean/ManyBody/Sites/OrderedNorm.lean` — ordered projective norm `ManyBody.orderedNorm`, submultiplicative bipartition norm `ManyBody.splitNorm`, unitary invariance, dual bounds, and shift-and-clock on-site unitary expansions.
  - `QICLean/ManyBody/Dynamics/OrderedLocality/{Piecewise,Identities,Supremum,DifferenceBound,Bounds}.lean` — real-time unitary locality bounds (Lemma 1 and Proposition 2). The locality supremum `ManyBody.orderedLocalitySup` is taken over finite piecewise-constant local Hamiltonian schedules (closed under time truncation and post-time on-site unitary conjugation in the $N$-step Duhamel induction), and the large-time bound is obtained via Picard–Gronwall on `ManyBody.splitNorm` in the interaction picture.
  - `QICLean/ManyBody/Entropy/GibbsMarkov/{Defs,ComplexPower,StripFunction,GlobalMarkov}.lean` — Gibbs state, free-energy variational principle, MED free energy, Wolf thermal area law, complex-power strip functional, Proposition 1, and Theorems 1–3 instantiated with shared explicit closed-form constants `globalMarkovPrefactor D d r_H` and `globalMarkovDecayRate D d r_H`.

## Local Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to the Palomar Registry are made at https://submit.palomar-registry.org/.

## Licence

Released under the [Apache License 2.0](LICENSE). The 107 vendored foundational modules and 12 Global Markov modules under `QICLean/` derive from [`LionSR/QICLean`](https://github.com/LionSR/QICLean) (commit `9589affe`, Apache-2.0, © QICLean / TNLean contributors) and were modified to add Lean `v4.37.1` `module` headers and visibility annotations.
