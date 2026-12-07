# Perfect Roman domination on the generalized Petersen graphs P(n,3)

An AI-assisted research manuscript and reproducible proof. Public release, 7 December 2026. The manuscript has not undergone journal peer review.

Give each vertex a label 0, 1, or 2. Every vertex labelled 0 must have exactly one neighbour labelled 2. The least possible sum of labels on the generalized Petersen graph $P(n,3)$ is

$$
\gamma^P_R(P(n,3)) =
\begin{cases}
10 & n=9,\\
4\lceil n/4\rceil & n\ge 7,\ n\ne 9.
\end{cases}
$$

The first values, starting at $n=7$, are $8,8,10,12,12,12,16,16,16,16$. Doğan and Toprakkaya explicitly asked for the exact value in Section 7 of their paper on $P(n,2)$. [Original paper](https://www.mdpi.com/2073-8994/18/11/1942#sec7-symmetry-18-01942)

[Read the manuscript (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Formal theorem](Petersen.lean) · [Independent Python verifier](verify.py)

## Why a finite calculation proves an infinite family

The choice of vertices labelled 2 determines the cheapest legal label on every other vertex. A moving window of eight bits records enough information to compute the cost of one pair of vertices. For each length $m$, a $256\times256$ matrix records the minimum cost of a walk between each ordered pair of windows. The least diagonal entry gives the answer for a cyclic graph.

For **every** pair of endpoints, the length-26 entry is the length-22 entry plus four. The minimum-cost recurrence commutes with adding a constant, so the same identity holds at every later length. A finite list of initial costs therefore determines the answer for all $n\ge7$.

## Reproduce the proof

With Python 3.10 or later, run the following in the repository directory. The verifier uses the standard library.

```sh
python verify.py
```

It regenerates the transitions, compares all 65,536 endpoint pairs and checks the small graphs $n=7,8,9$ directly by enumerating all choices of vertices labelled 2.

With [Lean 4](https://lean-lang.org/install/) and its Lake build tool, run

```sh
lake build
```

The toolchain is pinned to Lean 4.8.0 and uses Lean's standard library. The formal statement in `Petersen.lean` proves both existence of an optimal labelling and a lower bound for every legal labelling. Two finite checks in `FiniteCertificate.lean` use `native_decide`, so the proof trusts Lean's compiled evaluator for those checks. The independent Python implementation extends paths at the opposite end and checks the same matrix entry by entry.

## 中文摘要

本文回答了广义彼得森图 $P(n,3)$ 上完美罗马支配数的取值问题。对每个 $n\ge7$，最小权重都是 $4\lceil n/4\rceil$，唯一例外是 $n=9$，此时最小权重为 10。证明把合法标号化成有限状态图上的闭游走，再用递推证明答案每隔四步增加四。稿件和证明由 OpenAI Codex 在用户委托下生成，公开供复核，尚未经期刊同行评审。
