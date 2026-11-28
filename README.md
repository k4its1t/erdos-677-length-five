# Erdős problem 677 at length five

For $M_5(n)=\operatorname{lcm}(n+1,\ldots,n+5)$ and $0\le n<m$, equality $M_5(n)=M_5(m)$ occurs exactly at the four pairs below. In each pair the two blocks overlap, so two disjoint blocks of five consecutive positive integers always have different LCMs.

| Earlier start $n$ | Later start $m$ | Common LCM |
| ---: | ---: | ---: |
| 0 | 1 | 60 |
| 4 | 5 | 2,520 |
| 9 | 10 | 60,060 |
| 14 | 15 | 232,560 |

[Read the paper (PDF)](paper/erdos677-k5.pdf) · [LaTeX source](paper/erdos677-k5.tex) · [Lean code](lean) · [Computation scripts and outputs](certificates)

Danesh and Bianchetti reduced this case to seven genus-two curves and reported the same four pairs in their bounded search. The paper proves the completeness of the four-pair list using an exact continued-fraction enumeration and an abelian logarithm bound with certified lattice reduction. [Danesh and Bianchetti, Section 6.4](https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf#page=25)

## Compile the paper

Run `latexmk -pdf -outdir=build paper/erdos677-k5.tex` from the repository root with an AMS-LaTeX installation and the Latin Modern fonts.

## Replay the computations

Python 3.12 with the pinned versions below was used. Run with Python assertions enabled.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r certificates/requirements.txt
cd certificates
../.venv/bin/python check_slopes.py --digits 100000
../.venv/bin/python jacobian_data.py
../.venv/bin/python check_height_bounds.py
for ratio in 3:4 2:3 1:2 1:3 1:4 1:6 1:12; do
  ../.venv/bin/python abelian_log_bound.py "${ratio%:*}" "${ratio#*:}"
done
```

- `check_slopes.py` covers $n\le 10^{100000}$ for every $m>n$. Its summary should match `cf-100000.log`.
- `jacobian_data.py` checks good reduction, absolute simplicity and the torsion calculation over each quintic field using exact finite-field arithmetic.
- `check_height_bounds.py` checks the root separation, canonical-height intervals and every leading principal minor needed for the height pairing bound.
- `abelian_log_bound.py` encloses the periods and logarithms, certifies the rounding in the lattice, and checks the resulting distance bound. Every run should report `distance_squared_positive: true`.

The Mordell–Weil bases and Kummer coordinate bit lengths come from Magma V2.30-1. To regenerate the outputs from the scripts, run this from `certificates/` with Magma installed.

```sh
for script in basis-*.m heights-*.m; do
  magma "$script"
done
```

The basis scripts check the rank upper bound, full-group computation, and a unimodular basis change, with the proof bound for class groups set to the Minkowski bound. The height scripts print two arrays of exact bit lengths. The corresponding JSON files preserve the calculator outputs used for the proof. Each script can also be run on the [Magma calculator](https://calculator.magma-maths.org/).

## Build the Lean files

From the repository root, use `lake build` with Elan. The toolchain is pinned to Lean 4.36.0. The project uses Lean's standard library.

| Declaration | Lean-checked statement |
| --- | --- |
| `Erdos677LengthFive.lcm5_mul_defect` | Exact product-to-LCM identity |
| `Erdos677LengthFive.no_disjoint_collision` | Disjoint noncollision for $n\le10^{30}$, with $m$ unrestricted |
| `Erdos677LengthFive.overlapping_collision_iff` | Exact overlapping classification at every start |
| `Erdos677LengthFiveGlobal.collision_has_sextic_point` | Reduction of every collision to one of the seven homogeneous sextic equations |
| `Erdos677LengthFiveGlobal.classify_equal` | Global classification given the two external certificate propositions |

The arguments of the global theorem are `ContinuedFractionCertificate` for $n\le 10^{100000}$ and `AbelianLogarithmCertificate` for larger $n$. The paper and computer-assisted proof supply these propositions outside Lean.

## 中文摘要

对任意整数 $0\le n<m$，两段长度为五的连续正整数具有相同最小公倍数，当且仅当起点是 $(0,1),(4,5),(9,10),(14,15)$ 之一。四对区间均有重叠。论文用连分数精确枚举覆盖 $n\le10^{100000}$，并用亏格二 Jacobian 上的阿贝尔对数和经认证的格计算排除其余起点。
