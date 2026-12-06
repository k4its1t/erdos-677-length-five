# Erdős problem 677

This repository collects results on equal least common multiples of two blocks of consecutive positive integers. The main manuscript contains complete computer-assisted classifications at lengths five and six, finite exclusions and arithmetic restrictions at length seven, and uniform results for arbitrary lengths.

[Consolidated paper (PDF)](paper/erdos677.pdf) · [LaTeX source](paper/erdos677.tex) · [Lean project](lean/) · [Certificate instructions](certificates/README.md)

For $M_k(n)=\operatorname{lcm}(n+1,\ldots,n+k)$, the following lists every equality $M_k(n)=M_k(m)$ with $0\le n<m$ at lengths five and six. Each pair overlaps.

| Length | Earlier start $n$ | Later start $m$ | Common LCM |
| ---: | ---: | ---: | ---: |
| 5 | 0 | 1 | 60 |
| 5 | 4 | 5 | 2,520 |
| 5 | 9 | 10 | 60,060 |
| 5 | 14 | 15 | 232,560 |
| 6 | 3 | 4 | 2,520 |
| 6 | 5 | 6 | 27,720 |
| 6 | 13 | 15 | 1,627,920 |

At length seven the paper excludes every disjoint pair with $m\le 10^{5{,}000{,}000}$. It gives the rank and endomorphism certificates for the product curves, an exact Frobenius density for the prime-divisor test, and a conditional exclusion under an explicit radical inequality. At length eight it excludes every disjoint pair with $m\le 10^{1000}$, establishes the $V_4$-splitting, $\End_{\overline{\QQ}}(\Jac(E_{b/a}))=\ZZ$, Picard number one, and $p$-adic Mordell--Weil ranks of the octic and quartic product curves, and proves exact Frobenius densities ($8463/32768$ single-variable and $1475103/8388608$ joint) with common forbidden primes $73$ and $149$. It also classifies all overlapping equal-LCM pairs at lengths seven and eight, and embeds the fourth-order shifted-square reductions into the Pell family $k^2-3t^2=1$. The global length-seven and length-eight questions and the unrestricted conjecture remain open in this work.

For arbitrary lengths the paper treats fixed rational slopes, prime-power transport, quantitative sparsity, and exact search ranges. It also excludes all admissible rational-power product-ratio branches for $7\le k\le112$, with no start bound in those branches, which globally rules out every proper rational-power branch of slope degree $h\in\{1,\ldots,18\}\cup\{20,22,24\}$ across all $k\ge1$.

## Build

Run `lake build` at the repository root with Elan. The pinned Lean version is 4.36.0, and the Lean code depends only on `Std`.

Build the paper with an AMS-LaTeX installation and the Latin Modern fonts.

```sh
cd paper
mkdir -p ../build
latexmk -pdf -outdir=../build erdos677.tex
```

## What Lean verifies

| Module | Scope |
| --- | --- |
| [`Erdos677LengthFive`](lean/Erdos677LengthFive.lean) | Defect identity, every overlapping equality, and the disjoint exclusion for $n\le10^{30}$ with $m$ unrestricted |
| [`Erdos677LengthFiveGlobal`](lean/Erdos677LengthFiveGlobal.lean) | Sextic reduction and classification given the two external continued-fraction and abelian-logarithm certificate propositions |
| [`Erdos677LengthSix`](lean/Erdos677LengthSix.lean) | Cubic reduction and classification given the external integral-point covering proposition `IntegralCover` |
| [`Erdos677LengthNineRatioEight`](lean/Erdos677LengthNineRatioEight.lean) | The unbounded branch $P_9(m)\ne8P_9(n)$ for every $n<m$, proved within the kernel |
| [Remaining modules](lean/) | Identities, finite certificate data, and implications used by the transport, approximation, projection, and residue computations |

The manuscript and companion computations prove the external certificate propositions used in the two short-length classification theorems. The general analytic and geometric arguments are given in the paper.

The [earlier length-five manuscript](paper/erdos677-k5.pdf) is available as a standalone version.

## 中文摘要

整合稿给出长度五、六的全部等值起点对与长度七、八的全部重叠等值起点对，排除长度七中后段起点不超过 $10^{5{,}000{,}000}$ 的不相交碰撞以及长度八中后段起点不超过 $10^{1000}$ 的不相交碰撞。论文也收录长度七、八的几何与 $p$-进秩证书、Chebotarev 素因子限制、条件排除与无穷 Pell 族 $k^2-3t^2=1$ 统一约化，以及任意长度的稀疏性与有理幂全局度数推论（全局排除斜率次数 $h\in\{1,\ldots,18\}\cup\{20,22,24\}$ 的真有理幂分支）。长度七、八的全局情形和原猜想仍待解决。仓库包含 Lean 证明、计算脚本和对应证书。
