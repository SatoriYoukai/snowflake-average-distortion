# Uniform average distortion of Banach space snowflakes

This Lean project proves the affirmative answer to [Naor's Question 38](https://arxiv.org/pdf/1905.01280v2#page=31). It gives the bound $3$ for all $1\le p<\infty$ and $0<\omega<1$.

## Statements

Import `Snowflake` to use both principal theorems.

* [Snowflake.question38](Snowflake.lean) places one real $D\ge1$ outside the quantifiers for the exponents, the separable real Banach space and the Borel probability measure. The proof takes $D=3$.
* [Snowflake.average_snowflake](Snowflake/Main.lean) gives the explicit bound $3$ in second-countable real normed spaces, without a completeness assumption. Mathlib supplies second countability from separability in a normed space.

For each measure $\mu$, the same function $f:X\to X$ satisfies both

$$
\|f(x)-f(y)\|\le 3\|x-y\|^\omega \qquad (x,y\in X)
$$

and

$$
\iint\|x-y\|^{p\omega}\,d\mu(y)\,d\mu(x)
\le \iint\|f(x)-f(y)\|^p\,d\mu(y)\,d\mu(x).
$$

Distances use the given norm. Exponents are real. The iterated nonnegative integrals take values in $[0,\infty]$. Each integrand is a nonnegative real embedded by `ENNReal.ofReal`. The global bound implies continuity of the chosen map.

## Proof guide

1. [Definitions](Snowflake/Defs.lean) set $F_z(x)=\|x-z\|^{\omega-1}(x-z)$. At $x=z$ scalar multiplication by the zero vector gives zero. The output energy already includes the factor $3/2$ on distances.
2. [The upper bound](Snowflake/Upper.lean) gives the global Hölder constant $2$ for $F_z$. [Jensen's inequality](Snowflake/Jensen.lean) and [the three-point identity](Snowflake/Triple.lean) bound three times the input energy of one edge by the sum of the three rescaled output energies.
3. [Cyclic averaging](Snowflake/Average.lean) uses a measure-preserving permutation of the triple product and Tonelli's theorem. [Finite input energy](Snowflake/Select.lean) allows selection by strict monotonicity of the integral. [Infinite input energy](Snowflake/Infinite.lean) forces infinite output energy for every centre by two applications of a power bound.
4. [Assembly](Snowflake/Main.lean) takes $f=(3/2)F_z$ at the selected centre. [The library root](Snowflake.lean) specializes to the hypotheses in the question.

## Reproduction

The [toolchain](lean-toolchain) fixes Lean 4.33.1. The [Lake file](lakefile.toml) pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. Keep the [manifest](lake-manifest.json) for the transitive revisions. From this directory, with Elan, Git, GNU Coreutils and network access for fresh dependencies, run

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Snowflake
lake env lean Audit.lean
~~~

[Audit.lean](Audit.lean) prints both principal signatures and the axiom dependencies of all nine public theorems. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Verification record

Two Linux builds used Lean 4.33.1. One compiled the ten project sources individually without reusing project build artifacts. A separate Lake build verified the thirteen source and configuration files before and after compilation, checked the nine dependency revisions against the manifest and ran the audit. Both builds finished without warnings. The two theorem signatures and all nine axiom reports agreed. Each report listed only `propext`, `Classical.choice` and `Quot.sound`.

Both builds used existing precompiled dependencies. A fresh network download of the dependency cache was not tested.
