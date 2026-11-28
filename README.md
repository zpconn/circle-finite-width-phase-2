# Finite-width bias on the circle

Two copies of a network share their initialization and training data. Changing the hidden-layer learning rate changes their mean prediction around the circle. This follow-up asks what causes the finite-width bias in that difference. The reference network uses two-dimensional Gaussian hidden vectors and no biases. Its training data are an odd regular polygon with labels $1+\cos u$.

For width $m$ and grid size $N$, the measured response is $D=N^2(Y_{1/2}-Y_2)$ and the predictor is the initial deficit $X=1-Q_N f_0$. The positive reference shortfall is $S=c_N-\mathbb E[XD]/\mathbb E[X^2]$. Under mirrored initialization $X=1$ and the estimand becomes a difference of means. All reported power laws are fitted over specified finite widths.

## Experiments

| Experiment | Comparison | Evidence |
|---|---|---|
| Reference | Replayed 3,216 ordinary ReLU pairs | [Predecessor audit](predecessor.md) |
| 1A | Trainable weights with frozen gates, with both global and training-only freezing | [Frozen-gate study](frozen/README.md) |
| 1B | Softplus, GELU, squared ReLU and LeakyReLU | [Population slopes](kernel-reference.md) · [Smooth flow](activation_flow.md) |
| 1C | Exact frozen empirical tangent-kernel interpolants on the original seeds | [Static disorder](static-method.md) |
| 1D | Five rates, six odd grids, six widths and two targets under mirrored initialization | [Single-copy and contact measurements](antisymmetric.md) |
| 1E | Independent widths, four step sizes and a substepped subset | [Integrator and replication](refinement.md) |

The six prescribed widths range from 512 to 524,288. The original research brief gives the conditional theoretical targets and the criteria for beginning a Lean formalization. [Research objective](OBJECTIVE.md) · [Statistical methods](inference.md) · [Related theory](related-work.md)
