# Uniform average distortion of Banach space snowflakes

Siyuan Li

The [paper](main.pdf) ([LaTeX source](main.tex)) answers [Question 38 in Assaf Naor's *An average John theorem*](https://arxiv.org/pdf/1905.01280v2#page=31) affirmatively. The universal bound is $3$. We do not claim that it is optimal.

For every separable Banach space $X$, every Borel probability measure $\mu$ on $X$, every real $1\le p<\infty$ and every $0<\omega<1$, a single map $f:X\to X$ satisfies

$$
\|f(x)-f(y)\|\le 3\|x-y\|^\omega\qquad(x,y\in X)
$$

and

$$
\iint \|f(x)-f(y)\|^p\,d\mu(x)\,d\mu(y)
\ge \iint \|x-y\|^{p\omega}\,d\mu(x)\,d\mu(y).
$$

The two integrals may be infinite. The map may depend on $\mu$, $p$ and $\omega$.

## The idea

Apply the odd map $R(u)=\|u\|^{\omega-1}u$, with $R(0)=0$, to the three oriented sides of a triangle. Call the resulting vectors $P,Q,T$. Each pairwise sum is a difference of two images under a translate of $R$. The identity

$$
2P=(P+Q)+(P+T)-(Q+T)
$$

recovers the first edge from the three differences. Convexity and averaging over independent vertices give a centre $z$ for which $f(x)=(3/2)R(x-z)$ has the required average lower bound when the input integral is finite. For infinite input integral every centre works. The global Hölder bound for $R$ is $2$.

## Formal proof and reproduction

The [Lean 4 project](lean/README.md) proves both [the universally quantified statement](lean/Snowflake.lean) and [the explicit bound of three](lean/Snowflake/Main.lean). It uses real normed spaces. A complex space can be viewed as a real one with the same norm.

To verify the distributed files and rebuild the paper, use GNU Coreutils and pdfLaTeX with `geometry`, `amsmath`, `amssymb`, `amsthm` and `hyperref`. The source uses `microtype` when installed. The metadata of a rebuilt PDF may differ.

~~~sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
~~~

With Elan, Git and network access for the pinned dependencies and caches, run

~~~sh
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build Snowflake
lake env lean Audit.lean
~~~

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI Codex with GPT models developed the proof, drafted the manuscript, wrote the Lean code and conducted internal AI reviews. No independent human peer review is claimed.
