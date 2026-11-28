# Numerical checks at 2,147,483,648 neurons

The [registered cohort](n3-2b-design.md) uses independent PCG64 families 196–259 with shared prefixes across three widths. Every new width-$2^{31}$ network has $2^{30}$ independent Gaussian triples, each contributing its two mirrored members. All reported mean endpoints come from training the sampled finite networks. The control expectation is computed separately.

## Width representation

Python integers count triples, offsets and static-control block sizes. The streaming ABI uses signed 64-bit half-width, loaded and replayed counts, including bounds checks before accepting a chunk. The scale is computed as `sqrt(2. * half)`. Native near-neuron/member indices use `size_t`. The small mask indices and the maximum 1,051,648 time steps fit in native `int`. The checks construct handles for half-widths $2^{30}$, $2^{31}+17$ and $2^{32}+1$, reject an overfeed and reject a fit after a one-triple feed. They also verify the Python static block lengths sum to these half-widths. The production records test the full ingest, fit and replay paths at $2^{30}$ triples.

## Reduction and termination tests

Production computes the float64 Heun dynamics using the certified far-neuron Gram matrices and explicitly evolved near-neuron states. For the population readout it recovers the signed within-pair norm difference as a difference of squared norms divided by the sum of the two norms. It accumulates the pair totals and the radial shells in long double. Static control moments use float64 BLAS reductions in chunks of 65,536 and exactly 64 statistical blocks. The microscopic flux uses a separate chunked sum.

An independent arithmetic replay on width $2^{31}$, families 196 and 197 at $h=1/256$, changes four numerical operations together. It accumulates the initial permanent-mask Gram matrices in extended precision, sums the block-end residual directly in extended precision, and measures the population endpoint through the two signed products $a_+\|w_+\|+a_-\|w_-\|$ using extended-precision norms and accumulation. It uses chunks of 32,749 and accumulates the BLAS chunk sums and microscopic flux in extended precision. The ordinary Heun stages still use float64. On this platform long double has at least 64 significand bits. The comparison covers the complete training and readout pipeline and preserves all four paired endpoints. The per-component differences give observed sensitivities for these two draws.

The stopping rule checks training RMS at each certified block boundary. The first checkpoint at or below $10^{-13}$ and the physical horizon $H=1027$ are both possible terminal endpoints. The reported projection $p r=b\,\overline{f-y}$ uses the population kernel projection for the chosen rate. Subtracting $9\sqrt m\,p r$ gives the projected coefficient diagnostic. The termination table compares the direct and projected late endpoints per width and for both extrapolation functionals.

## Replay

Run from the repository root with a Python interpreter containing NumPy and SciPy. Generate into an empty destination. The primary and refined runners open fresh CSV files exclusively.

```sh
export OPENBLAS_NUM_THREADS=1
g++ -std=c++17 -O3 -fPIC -shared n3_step_stream.cpp -o /tmp/n3_step_stream.so
g++ -std=c++17 -O3 -DN3_REFERENCE_REDUCTIONS -fPIC -shared n3_step_stream.cpp -o /tmp/n3_step_stream_2b_reference.so
python n3_step_stream.py --library /tmp/n3_step_stream.so \
  --output results-next/n3-width-2b.csv --widths 134217728 536870912 2147483648 \
  --start-seed 196 --seeds 64 --workers 10 --step .00390625
python n3_2b_refinement.py --folder results-next --library /tmp/n3_step_stream.so --workers 4
python n3_step_stream.py --library /tmp/n3_step_stream_2b_reference.so \
  --output results-next/n3-width-2b-reductions.csv --widths 2147483648 \
  --start-seed 196 --seeds 2 --workers 2 --step .00390625 --chunk 32749 --reference-sums
python n3_2b_check.py --folder results-next --library /tmp/n3_step_stream.so
```

The checker verifies every registered key, frozen control, near-pair count, stopping condition, residual norm, radial shell sum and adjusted coefficient before writing the numerical summaries. The `--indices-only` option runs the 64-bit checks alone.
