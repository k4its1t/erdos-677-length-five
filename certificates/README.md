# Reproducing the certificates

Run the commands from the repository root unless a block starts with `cd`. The Python programs were checked with Python 3.12 and with assertions enabled. Some searches use substantial time or memory, as detailed below.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r certificates/requirements.txt
```

## Length five

```sh
cd certificates
python check_slopes.py --digits 100000
python jacobian_data.py
python check_height_bounds.py
for ratio in 3:4 2:3 1:2 1:3 1:4 1:6 1:12; do
  python abelian_log_bound.py "${ratio%:*}" "${ratio#*:}"
done
```

`check_slopes.py` covers $n\le10^{100000}$ with unrestricted $m$. The height calculations verify the required Gram bounds. The abelian logarithm calculations should each report `distance_squared_positive: true`. Recorded outputs are in `cf-100000.log`, `jacobian-data.log`, `height-bounds.log`, and the seven `abelian-*-certified.log` files.

Magma V2.30-1 provided the complete bases and primitive Kummer coordinate bit lengths. Run the basis and height commands from `certificates/` with Magma installed.

```sh
for script in basis-*.m heights-*.m; do
  magma "$script"
done
```

The JSON files preserve the corresponding outputs. The basis scripts check the rank bound, the completeness flag, and the unimodularity of the change of basis with the Minkowski class-group proof bound.

## Length six

```sh
cd certificates/k6
python classify_k6.py
magma mordell_weil.m
gp -fq < rank_crosscheck.gp
```

The Python script checks the chart and height constants, the Arb-enclosed periods and lattice bounds, and 69,024 exact coefficient vectors in four integer balls. `classification.log` records the complete affine integral-point tables. The Magma and optional PARI/GP scripts regenerate the full-basis certificate and the independent rank and torsion check, respectively. The archived outputs are in `magma-verification.json` and `pari-verification.log`.

## Length seven

The first group replays the finite computation and the shifted-square weight bounds. `audit_results.py` checks the archived coverage and representative computations. The full continued-fraction run uses 64-bit FLINT and its shared library. Use `--digits 100 --ratio 12/1` for a quick check, or `--library` if FLINT is installed separately.

```sh
cd certificates/k7/quartic
python audit_results.py
python prior/Erdos677LengthSevenJets.py --cell-digits 1000
python Erdos677LengthSevenQuartic.py --digits 5000000
python Erdos677LengthSevenQuartic.py --digits 10000000 --ratio 12/1
python weight_cutoff.py
python absolute_factors.py
python hasse_witt.py
```

The rank certificates use NumPy in addition to the shared dependencies. The full degree-six extension counts can use about 1.5 GB of memory. Archived results give the rank bounds branch by branch.

```sh
cd certificates/k7/ranks
python -m pip install 'numpy>=2'
c++ -O3 -std=c++17 quotient_counts.cpp -o quotient_counts
python audit_seven_rank.py
python grid_logarithms.py --prime 2 --accuracy 100
python grid_logarithms.py --prime 2 --accuracy 80
python quotient_orders.py 11 13 17 19 23 > orders.jsonl
for p in 29 31 37; do
  python quotient_order_short.py "$p" > "orders-$p.jsonl"
done
for p in 2 3 5; do
  python residue_rank.py --log-prime "$p" --orders orders.jsonl orders-29.jsonl orders-31.jsonl orders-37.jsonl
done
python quotient_endomorphisms.py orders.jsonl orders-29.jsonl orders-31.jsonl orders-37.jsonl
```

The last two length-seven checks verify constants and Frobenius witnesses, including the common prime obstruction at 1559.

```sh
python certificates/k7/radical/Erdos677RadicalConstants.py
python certificates/k7/frobenius/verify_residues.py
```

## Length eight, overlaps, Pell family, and global slope degrees

All scripts below use only the Python 3.12 standard library (no third-party packages required):

```sh
python3.12 certificates/k8/geometry_k8.py
python3.12 certificates/k8/ranks_k8.py
python3.12 certificates/k8/verify_residues_k8.py
python3.12 certificates/k8/search_k8_quartic.py --digits 1000
python3.12 certificates/overlaps/classify_overlaps.py
python3.12 certificates/pell/verify_pell_family.py
python3.12 certificates/powers/verify_global_degree_bound.py
```

These verify the 13 length-eight branches (smoothness, $V_4$-splitting, pairwise non-isogeny, $\End_{\overline{\QQ}}\Jac(E_{b/a})=\ZZ$, Picard number one, $3$-adic and $5$-adic Mordell--Weil ranks, Burnside-basis Galois group $(W_J)^4\rtimes D_4$, Chebotarev densities, forbidden primes $73$ and $149$, and Worley quartic exclusion up to $m\le10^{1000}$), the complete overlapping pairs for $5\le k\le8$, the Pell family $k^2-3t^2=1$, and the global exclusion of proper rational-power slope degrees $h\in\{1,\ldots,18\}\cup\{20,22,24\}$.

## Rational-power branches and finite searches

```sh
cd certificates/powers
python audit_centered_runs.py
python Erdos677PowerRatios.py
python Erdos677CenteredRunge.py --first 33 --last 112
```

The audit checks that all 1,840 admissible branches for $7\le k\le112$ are present, verifies their exact height cutoffs, and checks the Farey enumeration on small independent cases. The latter two commands directly re-enumerate the candidates. The full range includes about 105 million primitive directions.

```sh
cd certificates/uniform
python verify_uniform_constants.py
c++ -O3 -std=c++17 search_677_wide.cpp -o search_677_wide
./search_677_wide 300000000 15
python search_677_deep.py --first-length 5 --last-length 22 --exponent 100
c++ -O3 -std=c++17 verify_uniform_small_numerator.cpp -o verify_small_numerator
./verify_small_numerator 7 300000001 1562100000
./verify_small_numerator 8 300000001 1000000000
./verify_small_numerator 8 1000000001 2500000000
./verify_small_numerator 8 2500000001 5500000000
./verify_small_numerator 8 5500000001 10726905040
```

The wide calculation builds an integer sieve up to about $1.5\cdot10^9$ and needs several GB of memory. Run `./search_677_wide 10000 15` for a small check. The recorded ranges and outputs are in `expanded-results.txt` and `small-numerator-results.txt`. The latter includes the witness counts needed for the reduced-numerator theorem.
