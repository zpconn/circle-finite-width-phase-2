# Finite-width bias on the circle

Changing the hidden-layer learning rate of a two-layer ReLU network changes its mean prediction between training points on a circle. With mirrored Gaussian initialization and labels $1+\cos u$, moving ReLU gates produce a **positive deterministic shortfall of order $1/\sqrt m$** relative to the infinite-width kernel. This repository contains the research manuscript, proofs, raw experiments and reproduction scripts.

The experiments and Lean proofs use the predecessor in `white-box-undetectable-structure/release/layer-rate-bias/`, pinned at `5f4f35d`. The original solver and all seven archived predecessor tables are covered by the replay. [Pinned predecessor](https://github.com/zpconn/layer-rate-bias/tree/5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895) · [Reproduction](REPRODUCE-next.md) · [Machine-checked results](tier-one.md)

For width $m$ and grid size $N$, the measured response is $D=N^2(Y_{1/2}-Y_2)$ and the predictor is the initial deficit $X=1-Q_N f_0$. The signed reference shortfall is $S=c_N-\mathbb E[XD]/\mathbb E[X^2]$. Under mirrored initialization $X=1$. Each fixed odd $N\ge3$ then has a strictly positive limiting coefficient $\kappa(N)=\lim_{m\to\infty}\sqrt m\,S$. Its ratio to $N$ tends to 0.539304308606. For constant labels, the coefficient instead tends to 0.813914762858. [Fixed-grid derivation](boundary-limit.md) · [Large-grid calculation and positivity certificates](large_n.md) · [Simultaneous grid and width limits](uniform-width.md)

[Manuscript PDF](paper.pdf) · [Offline HTML with proof appendices](paper.html) · [Manuscript source](manuscript.md) · [Reproduction instructions](REPRODUCE.md) · [Original research brief](OBJECTIVE.md) · [Phase 2 objectives](NEXT-OBJECTIVE.md)

| Question | Finding |
|---|---|
| Does moving the gates matter? | For mirrored networks, freezing the gates gives fitted exponents of 0.999–1.010 across the three grids. Moving ReLU gives 0.464–0.481 on matched seeds. The five mirrored smooth or continuously differentiable activation fits give four-widest exponents of 0.975–1.045. [Frozen controls](frozen/README.md) · [Activation fits](results/activation-family-mirrored.csv) |
| Does the smooth theorem hold at infinite time? | Global gate freezing admits an inverse-width expectation bound at infinite time. Smooth activations with bounded derivatives and a positive definite population Gram admit the bound through deterministic observation times $e^{c_N m}$. A bounded smooth activation already falsifies the universal unrestricted endpoint claim. [Theorem and hypotheses](smooth-boundary-audit.md) · [Counterexample](smooth_endpoint_counterexample.md) |
| Does Softplus-2 retain a signed Gaussian half-power term? | With 1,024 static seed families per setting and 2,544 antithetic nonlinear pairs, all three widest root-scaled intervals include zero. The absolute-contribution envelope falls to 3.25–5.19% of its starting value. The signed exponent remains poorly identified. [Gaussian transfer and direct limit tests](gaussian_transfer.md) |
| How accurate is the ReLU coefficient? | All five paired Gaussian predictions fall inside the original widest-width intervals. Matching each network to its own predicted motion resolves a smaller systematic finite-width discrepancy. In the original 12 mirrored families, event-aware integration moves the extrapolated intercept from 1.302207 to 1.301975. Repeating the same two-width comparison on 64 independent families changes the intercept by 0.002953 at the same step. Independent measurements through 2,147,483,648 neurons give a corrected three-width intercept of 1.304832. Its numerical sensitivity interval [1.304348, 1.305319] covers 1.304715 within the original ±0.05% band. [Gaussian comparisons](gaussian_kink.md) · [Three-node calibration](n3-calibration.md) |
| What width is sufficient as $N$ grows? | $m/(N^6\log m)\to\infty$ suffices for convergence of $\sqrt m\,S/N$ at infinite time. For recovery of the slope itself, $m/N^3\to\infty$ suffices in probability and $m\ge C N^{7/2}\sqrt{\log(2N)}$ suffices in unconditional mean. At $m/N^2\to c>0$ the actual slope shortfall tends to a positive profile for $C\log N\le T_N\le N^{1/20}$. The sharp threshold for the signed final mean remains open. [Uniform bound](uniform-width.md) · [Sufficient widths](signed-row-audit.md) · [Critical profile on growing training horizons](critical-growing-horizon.md) |

## Experiments

| Experiment | Comparison | Evidence |
|---|---|---|
| Reference | Replayed 3,216 ordinary ReLU pairs | [Predecessor audit](predecessor.md) |
| 1A | Trainable weights with frozen gates, with both global and training-only freezing | [Frozen-gate study](frozen/README.md) |
| 1B | Softplus, GELU, squared ReLU and LeakyReLU | [Population slopes](kernel-reference.md) · [Smooth flow](activation_flow.md) · [LeakyReLU](leaky.md) |
| 1C | Exact frozen empirical tangent-kernel interpolants on the original seeds | [Static disorder](static-method.md) |
| 1D | Five rates, six odd grids, six widths and two targets under mirrored initialization | [Single-copy and contact measurements](antisymmetric.md) |
| 1E | Independent widths, four step sizes and a substepped subset | [Integrator and replication](refinement.md) |

The six prescribed widths range from 512 to 524,288. Independent-width runs and four step sizes put the original last-interval dip within sampling uncertainty. Positive-duration sliding appears in event-resolved trajectories. On a sliding face the square of the selected gate enters the diagonal tangent kernel and contributes even for constant labels. [Statistical methods](inference.md) · [Direct event measurements](antisymmetric.md) · [Kernel drift snapshots](kernel_drift.md) · [Related theory](related-work.md)

![Three comparisons of finite-width circle interpolation](results/phase-one.png)

The baseline archive contains 153 result tables with 153,460 rows, including summary statistics. The full solver checks, original-release replay checks and SHA-256 inventory verification passed. Run `python3 verify_archive.py` from this directory to verify the released data with the Python standard library. [Inventory](archive.sha256) · [Solver checks and reproduction](REPRODUCE.md)

The follow-up release contains the complete matched time-step ladder, event-resolved trajectories, critical-width tail audit and independent three-node calibration through 2,147,483,648 neurons. The original seven predecessor trajectory and summary tables were regenerated byte-for-byte. [Calibration study](n3-calibration.md) · [Phase 2 reproduction](REPRODUCE-next.md) · [Predecessor checksums](results-next/predecessor-replay.csv)
