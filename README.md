# How fast can one Collatz orbit grow?

[Six-page paper](paper/growth.pdf) · [Formal statements](Challenge.lean) · [Proofs](Solution.lean) · [Axiom audit](Audit.lean)

Consider the shortcut map $T$, which sends an even $x$ to $x/2$ and an odd $x$ to $(3x+1)/2$. We count the even inputs. Starting at 5, the first four steps visit $5,8,4,2,1$. Three inputs are even. The halving included in the first step does not count.

**Every fixed positive start has at least $(\log_2 m)^2/160-O_x(1)$ even inputs in the first $m$ steps.** The same bound holds for the number of blocks with at least one even input among the first $m$ consecutive blocks of any common length. The length can grow with $m$.

One implication concerns where those steps can occur. Cover all even input dates in the first $N$ steps by $r$ intervals of at most $b$ consecutive dates each. For any natural number $H$ with $x+1\le 2^H$,

$$
N < (H+b)2^{258+\lceil\sqrt{320r}\rceil}.
$$

For example, among the first $N$ steps one can select at least $(\log_2 N)^2/1280-O_x(\log N)$ even dates at mutual distance at least $\lfloor\sqrt N\rfloor$. This last deduction uses a greedy cover and is given in the paper.

For every fixed positive $x$ and all sufficiently large $m$, put $J=\lfloor\log_2 m\rfloor$. Then

$$
T^m x+1 \le (x+1)(3/2)^m \,3^{-\lfloor(J+1)^2/160\rfloor}.
$$

The threshold is explicit and very large. The estimate still allows exponential growth. The proof neither excludes another positive cycle nor implies convergence to 1.

## Where the argument differs from previous estimates

A single run of odd inputs has length at most $\log_2(x+1)$ from a start $x$. Iterating this observation gives a lower bound of order $\log m$ for the count at a fixed start. [Weaver's Theorems 1 and 2](https://rstation.ai/problems/collatz/papers/174/v1) already imply a qualitative saving by any fixed power of time and uniform divergence of the even count when the initial bit length is at most $m/32$. Those results concern groups of rises on the odd-to-odd clock. A single step on that clock may account for many even inputs here.

The proposed advance is the explicit single-scale rate, its squared-logarithm consequence and the bound on concentration in intervals. We use the pigeonhole principle twice. First we place a grid so every occupied block lies near a grid boundary. A change of variable gives a common multiplier on all steps. An integer relation between the sampled states would persist for many grid steps, until the growth of the states forces its coefficients to vanish. A second count gives too many different sums for the initial states to support.

## Lean verification

The result is split into eight statements in the namespace `CollatzGrowth`.

| Declaration | Content | Main proof |
|---|---|---|
| `local_bound` | Logarithmically many even inputs in one interval | [Blocks](Growth/Blocks.lean) |
| `count` | Squared-logarithm estimate over all large times | [Scales](Growth/Scales.lean) |
| `local_blocks` | One interval with arbitrary block length | [Blocks](Growth/Blocks.lean) |
| `blocks` | Accumulation for occupied blocks | [Scales](Growth/Scales.lean) |
| `cover` | Intervals with unrestricted start times | [Cover](Growth/Cover.lean) |
| `height` | Saving from a prescribed number of even inputs, including repetitions | [Correction](Growth/Correction.lean) |
| `bound` | Height with a squared logarithm in the exponent | [Envelope](Growth/Envelope.lean) |
| `growth` | Eventual saving by any fixed polynomial | [Height](Growth/Height.lean) |

[Grid](Growth/Grid.lean), [Orbit](Growth/Orbit.lean), [Encoding](Growth/Encoding.lean), [Bounds](Growth/Bounds.lean) and [Pointwise](Growth/Pointwise.lean) implement the common arithmetic argument. The public definitions and the finite bounds include zero as an input. The Challenge module contains one intentional placeholder per statement and is independent of the Solution module.

With the specified toolchain and the pinned Mathlib dependencies, the standard commands are

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Checks/Exact.lean
```

[Exact](Checks/Exact.lean) checks all statements against definitions given in a separate namespace and includes small examples of the clock convention. [Comparator configuration](comparator.json) · [Source and scope metadata](formalization.yaml). The local proof check used Lean directly with the pinned dependencies. Only the three standard axioms are allowed. A local axiom check is separate from running Comparator or obtaining registry acceptance.

## Authorship

Rahil Banthia directed the investigation and maintains this work. OpenAI Codex developed the mathematics, manuscript and Lean formalization. A separate Claude Opus 5.5 review checked the pointwise arguments and five corresponding formal statements. The block and covering results were added afterward. No human review or priority certification is claimed.
