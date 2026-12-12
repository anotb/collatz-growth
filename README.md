# How fast can one Collatz orbit grow?

[Six-page paper](paper/growth.pdf) · [Formal statements](Challenge.lean) · [Proofs](Solution.lean) · [Axiom audit](Audit.lean)

**How tightly can the even steps of a Collatz orbit cluster?** Start at any positive integer $x$. Divide the trajectory into consecutive blocks of $b$ steps each. Among the first $m$ blocks, at least

$$
\frac{(\log_2 m)^2}{160}-O_x(1)
$$

contain an even input. The constant depends only on the starting value. The bound holds for every positive block length $b$, even if it grows with $m$. Taking $b=1$ gives the same lower bound on the number of even inputs in the first $m$ steps.

We use the shortcut map $T$. An even input goes to $x/2$ and an odd input goes to $(3x+1)/2$. For example, the four steps $5\to 8\to 4\to 2\to 1$ have three even inputs. Grouping them into pairs gives two blocks with an even input.

## Spacing and growth

Suppose $r$ intervals of at most $b$ consecutive dates cover every even input in the first $N$ steps. The intervals can begin anywhere. For any natural number $H$ with $x+1\le 2^H$,

$$
N < (H+b)2^{258+\lceil\sqrt{320r}\rceil}.
$$

For example, among the first $N$ steps one can select at least $(\log_2 N)^2/1280-O_x(\log N)$ even dates at mutual distance at least $\lfloor\sqrt N\rfloor$. The paper derives this by a greedy cover.

For every fixed positive $x$ and all sufficiently large $m$, put $J=\lfloor\log_2 m\rfloor$. Then

$$
T^m x+1 \le (x+1)(3/2)^m \,3^{-\lfloor(J+1)^2/160\rfloor}.
$$

The paper gives an explicit starting time for this estimate. The bound still allows exponential growth.

## Relation to earlier work

A single run of odd inputs has length at most $\log_2(x+1)$ from a start $x$. Iterating this observation gives a lower bound of order $\log m$ for the count at a fixed start. [Weaver's Theorems 1 and 2](https://rstation.ai/problems/collatz/papers/174/v1) already imply a qualitative saving by any fixed power of time and uniform divergence of the even count when the initial bit length is at most $m/32$. Those results concern groups of rises on the odd-to-odd clock. A single step on that clock may account for many even inputs here.

Here we give an explicit rate on a single time interval, sum it over scales and bound how tightly the even steps can cluster.

The proof uses the pigeonhole principle twice. First we place a grid so every occupied block lies near a grid boundary. A change of variable gives a common multiplier on all steps. An integer relation between the sampled states would persist for many grid steps, until the growth of the states forces its coefficients to vanish. A second count gives too many different sums for the initial states to support.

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

[Grid](Growth/Grid.lean), [Orbit](Growth/Orbit.lean), [Encoding](Growth/Encoding.lean), [Bounds](Growth/Bounds.lean) and [Pointwise](Growth/Pointwise.lean) implement the common arithmetic argument. The [Challenge module](Challenge.lean) states the eight problems independently. The [Solution module](Solution.lean) proves them.

With the specified toolchain and the pinned Mathlib dependencies, the standard commands are

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Checks/Exact.lean
```

[Exact](Checks/Exact.lean) checks all statements against definitions given in a separate namespace and includes small examples of the clock convention. [Comparator configuration](comparator.json) · [Source and scope metadata](formalization.yaml). The proofs use only the three standard axioms.

## Authorship

Rahil Banthia directed the research and maintains this project. GPT in Codex developed the mathematics, wrote the paper and formalized the proofs in Lean. Anthropic Claude in Claude Code independently reviewed the pointwise argument and its five formal statements.
