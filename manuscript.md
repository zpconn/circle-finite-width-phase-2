# A deterministic square-root width correction from moving ReLU gates

For mirrored two-layer ReLU flow on each odd circle grid, we derive a strictly positive coefficient for the leading $m^{-1/2}$ shortfall in the expected paired population mean. The angular gate jumps contribute through both crossings and positive-duration sliding. With target $1+\cos u$, the coefficient per grid point tends to **0.5393043**. Ordinary Gaussian initialization has a different coefficient because the residual contains a random initial function. A separate calculation predicts its five widest measured shortfalls within their reported uncertainty. Globally frozen gates give an inverse-width bound. A bounded smooth activation with a nonintegrable paired endpoint shows why the smooth result requires a training-time assumption.

## The question

Two copies of a shallow network fit the same polygon. Giving one copy a larger hidden-layer learning rate changes how it interpolates around the circle. An infinite-width kernel predicts the difference between the copies. At finite width the ReLU network systematically falls short of that prediction. Does the shortfall come from the random initial tangent kernel, from the motion of the weights within a fixed activation pattern, or from changes in that pattern during training?

We repeated the original paired runs and changed each of these ingredients in turn. The frozen empirical kernel accounts for a small part of the bias. Restoring trainable weights with globally frozen gates still leaves the original positive signal absent. Restoring gate motion recovers a finite-width shortfall that survives exact cancellation of the initial network output. The size of the effect depends on the target, the initialization law and the observable used at prediction time. [Predecessor experiment](predecessor.md) · [Experimental design](OBJECTIVE.md)

## Network and observable

Write $x(u)=(\cos u,\sin u)$ and $f(u)=m^{-1/2}\sum_j a_j\sigma(w_j^\top x(u))$. The training grid consists of the angles $2\pi i/N$, with odd $N$. Let $Q_N$ and $Q$ denote grid and circle averages. Each copy minimizes $Q_N(f-y)^2/2$ by full-batch gradient flow. The readout rate is one and the hidden rate is $\tau$. The natural initialization uses independent standard Gaussian coordinates. Mirrored initialization draws half as many independent neurons and includes both $(a,w)$ and $(-a,w)$.

For each copy, let $Y_\tau=Q f_{\mathrm{end}}$ and $Z_\tau=Q f_0+b_{\tau,N}X$, where $X=1-Q_N f_0$. The population kernel determines $b_{\tau,N}$ by the ratio of its constant circle mode to its constant grid mode. The response, predicted slope and population shortfall are

$$D=N^2(Y_{1/2}-Y_2),\qquad c_N=N^2(b_{1/2,N}-b_{2,N}),\qquad S_m=c_N-\mathbb E[XD]/\mathbb E[X^2].$$

In particular, a positive shortfall means the fast copy moved **higher relative to its kernel prediction** than the slow copy, after weighting by $X$. The two copies share weights, so their difference can be estimated more precisely than either response alone. Under mirrored initialization $X=1$ pathwise. Comparing a mirrored mean to an i.i.d. regression coefficient therefore requires a separate argument about their laws. [Kernel calculations](kernel-reference.md) · [Regression identity and replay](predecessor.md)

## Main theorems

**1. Smoothness and the observation time.** Fix an odd grid, a target of grid mean one and a nondegenerate population training Gram at both rates. If $\sigma$ has three bounded continuous derivatives, the signed slope at time $t$ differs from the matching population-kernel slope $c_N(t)$ by at most $C_{N,L}/m$, uniformly over deterministic $0\le t\le m^L$ for each fixed $L$. This holds for mirrored and ordinary Gaussian initialization. Globally frozen ReLU has the same bound through infinite time. Extending that endpoint conclusion to every bounded smooth activation is impossible even on three nodes. [Upper bound](smooth-theorem.md) · [Counterexample](smooth_endpoint_counterexample.md)

**2. Positive ReLU correction.** For every fixed odd $N\ge3$, mirrored Gaussian initialization, $y=1+\cos u$ and every measurable selection of full-network Clarke gradient flow, the unconditional infinite-time shortfall satisfies
$$
S_m(N)=\kappa_{\rm mir}(N)m^{-1/2}+o_N(m^{-1/2}),\qquad \kappa_{\rm mir}(N)>0
$$
along even widths. The formula below computes $\kappa_{\rm mir}$ from one-dimensional trajectories indexed by the training node and the hidden-vector orientation. [Network-to-boundary limit](boundary-limit.md) · [Coefficient and positivity](large_n.md)

**3. Growing grids.** For the same target, $\kappa_{\rm mir}(N)=0.539304308606\ldots\,N+O(N^{-1})$. The normalized infinite-time bias $\sqrt m\,S_m(N)/N$ tends to this constant jointly if $m/(N^6\log m)\to\infty$. At $m/N^2\to c\in(0,\infty)$, we obtain a limiting multiple-gate crossing fraction at fixed time. A necessary and sufficient condition at that scale for the signed endpoint contrast is still open. [Joint endpoint bound](uniform-width.md) · [Critical-scale gate limit](threshold-critical.md)

## What changes when the gates are frozen?

The original $3{,}216$ ReLU pairs reproduced byte for byte. The shortfalls at width $524{,}288$ were $0.002280,0.005117,0.007457,0.009832,0.012133$ on the five original grids. Freezing the entire empirical kernel and solving its finite-dimensional interpolation system gives shortfalls of about $0.87,1.70,1.85$ **millionths** on the first three grids. A second-order expansion of the static estimator gives the respective coefficients $0.463,0.831,1.288$ multiplying $1/m$. The controlled estimates at the largest width cover those coefficients. [Static interpolation](static-method.md)

Freezing only the gates permits bilinear feature learning. If every neuron's initial angular hemisphere is retained at all inputs, the mean absolute training contribution to the regression shortfall has six-width exponents $1.003$, $1.033$ and $1.045$ in a held-out experiment on $N=3,5,7$. The signed dynamical and static terms can offset one another. At $N=3$ the resulting signal is too small to locate a signed exponent, even with 1,024 independent seed families. In a two-term fit $S_m=A/m+B/\sqrt m$, the held-out $N=3$ interval for $B$ is $[-0.000083,0.000102]$. At the same grid size the original ReLU value of $\sqrt m S_m$ at the largest width is $1.65$. [Frozen-gate estimates and fits](frozen/README.md)

The evaluation rule changes this finding in a measurable way. With gates frozen on the training nodes and a live ReLU at prediction time, the circle mean contains $a_j\|w_j\|/\pi$ for each neuron. The shortfall reverses sign. Both an effective power over the observed widths and $(A+B\log m)/m$ fit the data. A pure $A/m$ fit fails on each held-out grid. Less than one percent of initial hidden vectors have radius below $1/8$. These vectors account for the fitted logarithmic slope, with contributions of the other radii partly offsetting theirs. These data identify where the correction arises. Distinguishing a true logarithm from an effective power requires further control. [Radius-resolved held-out experiment](frozen/README.md)

Under mirrored initialization the signed globally frozen shortfall is much easier to resolve. With 256 seed families the six-width exponents are $0.999$ (0.979–1.015), $1.010$ (0.975–1.038) and $1.004$ (0.961–1.036). Ordinary ReLU on the first 24 matched seeds gives $0.464$, $0.481$ and $0.464$. This comparison isolates the role of gate motion when the initial output vanishes. [Matched mirrored study](frozen/README.md)

## Varying the activation

The infinite-width reference must change with the activation. For example, on seven points $c_N$ equals $0.245470$ for ReLU, $0.026431$ for squared ReLU, $1.139\times10^{-6}$ for GELU, and $1.959\times10^{-6}$ for Softplus with $\beta=2$. LeakyReLU has the *same* reference slope as ReLU at every leak tested. Its extra linear kernel component has zero constant mode on both the circle and the training grid. These differences in signal size matter when estimating a signed slope close to zero. [Reference slopes and independent checks](kernel-reference.md)

The LeakyReLU experiment covers 7,632 pairs. Over all six widths the nine grid-and-leak combinations yield exponents from 0.425 to 0.470. On the last interval they range from 0.468 to 0.493, and each 95% interval contains one half. The proposed linear amplitude rule fails on this grid. At leak $\gamma=0.5$, the largest-width values of $\sqrt m[S_m^{(\gamma)}-(1-\gamma)S_m^{(0)}]$ are $0.822$, $0.655$, and $1.090$, with all three paired intervals above zero. [Paired amplitude and exponent estimates](leaky.md)

With mirrored initialization, we fitted a common exponent to the three grids while allowing a separate signed amplitude on each grid. Matched bootstrap draws preserve the dependence across widths and grids. Over the four widest settings, the exponents for Softplus with $\beta=2,5,20$ are 0.975 [0.830, 1.100], 1.025 [0.906, 1.140] and 1.045 [0.926, 1.145]. GELU gives 1.015 [0.905, 1.085] and squared ReLU gives 1.010 [0.995, 1.025]. These are pointwise 95% intervals. All five support the inverse-width description of the mirrored experiments. Some individual grid amplitudes are too close to zero to resolve their own signed exponents. [Joint signed models](results/activation-family-mirrored.csv) · [Flow design and held-out cells](activation_flow.md)

The original six widths all exceed $\beta^2$ for each of the three proposed Softplus temperatures. A 256-seed extension for $\beta=20$ adds observations below 400. Comparing the intervals 64–256 and 512–2,048, estimated exponents rise from 0.625 to 0.930, 0.340 to 0.803, and 0.284 to 0.658. Only the $N=5$ pointwise interval for the increase excludes zero, by 0.003. The data suggest a crossover. Its location remains uncertain. [Crossover estimates](results/activation-flow-crossover-summary-comparison.csv)

The ordinary Gaussian sweep covers 12,720 smooth or squared-ReLU paired flows. For Softplus-2, the mean absolute deficit-weighted dynamical contribution gives four-widest exponents 1.005 [0.950, 1.060], 1.000 [0.925, 1.065] and 0.970 [0.897, 1.045]. Ordinary Gaussian Softplus-20 also has an identifiable *signed* family exponent of 1.005 [0.880, 1.130]. The weaker signed cells motivated a dedicated Softplus-2 comparison. [Individual fits](results/activation-fits.csv) · [Gaussian family fits](results/activation-family.csv)

**Signed Gaussian transfer for Softplus-2.** On each draw we split $D-c_NX=(D-D_{\rm emp})+(D_{\rm emp}-c_NX)$ at the empirical tangent-kernel endpoint $D_{\rm emp}$. We integrated the static part over readout signs, used 1,024 seed families per grid and width, and ran the nonlinear trajectories in both global readout orientations on 2,544 matched grid–width–seed combinations. At width 524,288 the estimates of $\sqrt m\,S_m$ in units of $10^{-4}$ are 0.072 [−0.948, 1.143], 0.162 [−0.491, 0.844] and −0.367 [−0.753, 0.003]. An upper envelope formed from the absolute static and dynamical contributions falls to 3.25%, 4.00% and 5.19% of its value at width 512. The largest-width data resolve substantial suppression. The four-widest signed exponent intervals span the entire search range and the extrapolated intercept at $N=7$ changes sign when a decaying logarithmic term is allowed. Both the signed exponent and the limiting intercept remain unresolved by these six widths. [Static anchor, sign pairs and root-width tests](gaussian_transfer.md)

## Five learning rates and two targets

At the widest setting, the following entries are the paired shortfall under mirrored initialization. A centered initial-kernel control reduces variance. There are 24 independent seed families per entry. The comparisons across targets and rates share exactly the same weights.

| $N$ | $y=1+\cos u$ | $y=1$ |
|---:|---:|---:|
| 3 | 0.001756 | 0.000943 |
| 5 | 0.003272 | 0.001043 |
| 7 | 0.004813 | 0.001101 |
| 9 | 0.006472 | 0.001098 |
| 11 | 0.008164 | 0.001134 |
| 15 | 0.010868 | 0.001115 |

Adding a cosine has little effect on the grid mean of the labels and a large effect on how the bias grows with $N$. A seedwise linear regression of $\sqrt m S_m$ on $N$ over $N=5,7,9,11,15$ gives a slope of $0.555$ (95% interval $0.510$–$0.600$) for the cosine target and $0.00475$ ($0.00247$–$0.00702$) for the constant target. The constant-target shortfall survives. For $y=1+\cos u$ at the largest width, the shift of the $\tau=2$ copy exceeds four times the $\tau=1/2$ shift for $N\ge5$. The $\tau=4$ shift comes in below four times the $\tau=1$ shift on every grid. One superlinear rate law would miss that change of behavior. [All single-copy shifts, uncertainties and gate counts](antisymmetric.md)

The distinction between initialization laws is already large at the widest observed setting. Matched-seed bootstrap intervals for $\sqrt m(S_{\rm Gaussian}-S_{\rm mirrored})$ exclude zero on all five overlapping grids. For $N=3$ the difference is $0.379$ (0.234–0.522). For $N=11$ it is $2.874$ (1.793–3.960). A coefficient calibrated to mirrored initialization needs its own Gaussian-regression extension before comparison to the original width table. [Matched comparisons](results/initialization-comparison.csv)

An event-resolved subexperiment enforced the attracting-face velocity constraint and localized release events. Of 64 configurations at $N=3,5$, widths 512 and 2,048, forty reached $t=32$ without an ambiguous event. All three step resolutions marked the same remaining 24 cases as competing-face contacts at the origin. Across the completed cases the finest run recorded 865 distinct clamped faces, with 0.265% of all neuron–node time spent on those faces. The mean absolute scaled endpoint discrepancy between ordinary Heun and the finest clamped trajectory declined from $4.81\times10^{-4}$ to $2.09\times10^{-5}$ under refinement. This directly verifies positive-duration sliding in the completed cases. It leaves the solution behavior at competing faces open. [Event solver, exclusions and one-neuron check](antisymmetric.md)

![Paired finite-width measurements on leaky and ordinary ReLU networks.](results/phase-one.png)

*Left:* Width-scaled shortfalls for three leaks. *Middle:* Dividing the mirrored shortfall by grid size exposes the target dependence. *Right:* Independent-width estimates change little under integration-step refinement. Bands and bars give pointwise 95% intervals. Paired comparisons use the shared draws. [Plot script](publication_figure.py)

## Which kernel entries move?

At $N=5$, $m=524{,}288$ and $t=4$, replacing the initial hidden gates with the current gates, holding the current parameters fixed, increases the projected single-copy rate by $0.0694\pm0.0087$ at $\tau=1/2$ and $0.3634\pm0.0290$ at $\tau=2$ in root-width units. The intervals are 95% pointwise Student intervals from 12 matched seed families. The readout channel contributes less than $0.00004$ in magnitude. For a binary ReLU mask the length of the vector sum over active grid nodes is the same for either allowed semicircle cardinality. At fixed readouts, changing between these masks therefore leaves the constant-to-constant hidden training Gram entry invariant. Most of the measured change in the projection couples the first harmonic to the mean. A fractional sliding gate requires a separate calculation.

In the same snapshot, gate replacement decreases the hidden feature's squared grid-to-circle quadrature error more in the fast copy. The net squared quadrature error nevertheless increases from initialization in both copies. The finite-time measurement identifies a mechanism for a positive projected rate. It does not establish loss of total high-frequency power during training. [Empirical tangent matrices, Fourier modes and refinement](kernel_drift.md)

## The last width interval

The last two intervals share their middle width. Joint seed resampling gives final-minus-previous exponent changes of $-0.064$ ($-0.160$ to $0.034$) and $-0.042$ ($-0.168$ to $0.081$) in the original $N=3,5$ samples. In a rerun using independent seeds at each width, the point estimates of both differences change sign. Reducing the Heun step from $1/4$ to $1/32$ changes the last-interval exponent by only $0.000013$ and $0.000261$. After controlling for initial-kernel noise, the independent last-interval estimates are $0.4825$ ($0.4286$–$0.5378$) and $0.4873$ ($0.4136$–$0.5648$). Sampling variability is sufficient to explain the observed dip. These observations leave room for subleading terms smaller than their uncertainty. [Independent trajectories and substep comparison](refinement.md)

## From gate motion to a coefficient

To pass from a typical initialization to the unconditional endpoint in Theorem 2, we need control of the rare initializations on which kernel tracking fails. With a fixed target and grid, both copies have endpoints even on these draws. A reduction of the training loss to a finite family of quartic polynomials, whose dimensions do not grow with width, bounds their path lengths. [Localization and selection proof](boundary-limit.md) · [All-seed endpoint bound](endpoint_integrability.md) · [Independent proof audit](proof-audit.md)

To compute the coefficient, fix a node $x_i$ and one of the two directions perpendicular to it. Let $r^*(t)=-e^{-A^*t}y$ be the population-kernel residual, with the grid normalization included in $A^*$. Set
$$
s=-r_i^*/N,\qquad
u=-N^{-1}\sum_{l\ne i}r_l^*\,\mathbf1_{w^\top x_l>0}(x_i\cdot x_l).
$$
In normal coordinates scaled by $\tau|a|/\sqrt m$, the paired motions obey $\dot z_\pm=\pm(u+s g_\pm)$, where $g\in\partial[z]_+$. Let $D_k(t)$ be the integral over the initial normal coordinate of the sum of the two $g^k$ values minus twice the initial binary gate. The whole-circle row has no leading jump: its hidden gradient at this face points along $w$ and is orthogonal to $x_i$. Projection of the training Gram gives the single-copy coefficient
$$
C_{\tau,N}=\frac{b_{\tau,N}N\tau^2}{\pi}\sum_i
\operatorname{avg}_{\rm orientations}\int_0^\infty
\big[(s/2-u)D_1-sD_2\big]\;dt .
$$
Here $\kappa_{\rm mir}=C_{2,N}-C_{1/2,N}$. Both the Gaussian normal density at the face and the readout moment $\mathbb E|a|^3$ enter the prefactor. The diagonal train Gram contains the square of the gate. On a sliding face, substituting $g$ for $g^2$ changes the answer. [Projection derivation](kink_projection.md)

Each branch is driven by two decaying exponentials. The identity $g\dot z=d[z]_+/dt$ converts the integrated projection to a terminal-coordinate integral. It remains valid while a neuron sticks. Two independent evaluations, one by transporting the initial intervals and one by integrating the terminal observable, agree within $5.69\times10^{-11}$ on all 60 combinations of grid, rate and target. At the three-node slow rate an attracting face becomes repelling. A rule imposed directly on the limiting inclusion could leave a slab pinned there. The empirical train Gram breaks the reflection symmetry at order $1/\sqrt m$; a nondegenerate residual fluctuation splits the two switching times. The physical branches leave immediately in the limit, with the same terminal absolute displacement on either outgoing side. [Three-node argument](boundary-limit.md) · [Independent transport comparison](boundary_transport.md)

| $N$ | Mirrored coefficient, $1+\cos u$ | Gaussian coefficient, $1+\cos u$ | Gaussian prediction $S_{524288}$ | Measured Gaussian $S_{524288}$ |
|---:|---:|---:|---:|---:|
| 3 | 1.30472 | 1.61136 | 0.002225 | 0.002280 |
| 5 | 2.41451 | 3.53486 | 0.004882 | 0.005117 |
| 7 | 3.60649 | 5.49876 | 0.007594 | 0.007457 |
| 9 | 4.69110 | 7.37427 | 0.010184 | 0.009832 |
| 11 | 5.81887 | 9.24840 | 0.012773 | 0.012133 |
| 15 | 8.00371 | — | — | — |

The mirrored sweep also measured each hidden rate separately. At $m=524288$, the 30 single-copy predictions for $1+\cos u$ fall inside the corresponding pointwise intervals across all six grids and five rates. Seven of the 30 constant-target single-copy intervals exclude their predictions. The slow-rate constant-target discrepancies persist after subtracting the static control; paired agreement alone can conceal them. [Single-copy calibration by rate and target](kink_projection.md)

The Gaussian calculation initializes the residual with all its random Fourier modes. For $F\sim\mathcal N(0,C_{\rm readout})$ it averages $(1-Q_NF)(C_{2,N}(F)-C_{1/2,N}(F))$ and divides by $\mathbb E[(1-Q_NF)^2]$. The rescaled empirical measure of neurons in each tube converges to a deterministic measure jointly with the initial-output central limit theorem. Varying a Gaussian sine coordinate orders the scalar characteristic paths and removes ambiguous repelling releases for almost every residual and initial normal position. The Gaussian integrand takes both signs even at $N=3$. The numerical evidence of a positive expectation applies to the grids tested. [Gaussian reduction](gaussian-limit.md) · [Gaussian scalar regularity](gaussian_regularity.md) · [Independent audit and sign example](gaussian-proof-audit.md)

All five paired predictions and all ten single-copy predictions lie inside the measured pointwise 95% intervals at the widest original setting. The paired predictions differ from their point estimates by 1.8–5.3%. A sharper comparison evaluates the face model on the same realized initial residual as the nonlinear network, and subtracts the empirical static endpoint. Across the five grids the predicted and observed paired motions have correlations of 0.988–0.996. The measured motions are systematically smaller, with all five paired discrepancy intervals below zero. Fitting a subleading $m^{-1/4}$ correction on the coefficient scale puts zero inside every limit-discrepancy interval, while a faster assumed correction gives a different conclusion on several grids. [Cubature, matched comparisons and correction sensitivity](gaussian_kink.md)

An independent mirrored cohort at width 33,554,432 makes the precision limit concrete. For $N=3$ and $1+\cos u$, the directly measured coefficient-scale shortfall is 1.300684 [1.299520, 1.301848], consistent with the smaller-width forecast 1.300263. A held-out linear extrapolation from widths $2^{23}$ and $2^{25}$ gives 1.302207 [1.300361, 1.304053], below the predicted limit 1.304715. At $2^{23}$ a fourfold step refinement reduces the paired estimate by a further 0.000199. For the constant target the extrapolation gives 0.692833 [0.691706, 0.693959] against 0.693173. Three-digit agreement remains unverified in these finite-network checks, so the empirical condition for beginning Lean formalization remains open. [Predeclared width check](boundary_transport_holdout_design.md) · [Held-out results](results/boundary_transport_holdout_analysis.csv)

![Gaussian shortfalls across five grids and directly measured mirrored shortfalls up to width 33.55 million.](results/coefficient-check.png)

*Left.* The Gaussian face-model prediction is shown at the same width as the original measurements. *Right.* Independent finite networks approach the mirrored prediction from below over this width range. Both panels show pointwise 95% intervals.

A third calculation integrates full nonlinear neuron trajectories against a deterministically weighted Gaussian population at finite kick size $\epsilon$. Every integration step recomputes the residual from the current nonlinear trajectories. At $N=3$, the finest cosine-target calculation gives 1.304690 at $\epsilon=6.25\times10^{-7}$, about 19 parts per million below 1.304715. For the constant target all ten single-copy comparisons across five grids agree within 6.1 parts per million at that kick size. These are independent numerical checks of the continuum dynamics. Finite samples also have a random initial kernel and random symmetry breaking at the three-node resonance. The held-out networks test the effect of this additional randomness. [Nonlinear continuum calculations and refinement](nonlinear-continuum.md)

**The constant target.** Its self-kick obeys $u=-s/2$. The linear gate defect cancels, but the attracting branch has $g=1/2$, so $D_2$ survives. The single-copy coefficient reduces exactly to $b_{\tau,N}\tau^2/(8\pi\lambda_{0,N}^2)$. The paired coefficient tends to $0.813914762858\ldots$ as $N$ grows. For the cosine target it instead grows linearly. At each fixed grid, positivity persists on an open neighborhood of the constant target: every measurable selection has positive lower limit for the scaled shortfall, and the limit exists for almost every target vector in that neighborhood. A tilted first harmonic and a target with a second harmonic also produce nonzero coefficients in the tested cases. At the two smaller grids with a second harmonic the widest measured values fell below the prediction, including on step refinement. [Target neighborhood proof](target-generality.md) · [Target-specific tests](boundary_transport.md)

**Growing grids.** For $y=1+\cos u$,
$$
\frac{\kappa_{\rm mir}(N)}N =
\left[\frac{\tau^2}{2\pi^2\lambda_1(\lambda_0+\lambda_1)}\right]_{\tau=1/2}^{\tau=2}
+O(N^{-2})=0.539304308606\ldots+O(N^{-2}),
$$
where $\lambda_0=(2+\tau)/\pi^2$ and $\lambda_1=(1+\tau)/8$. For all except a bounded number of nodes the two one-sided velocities have the same sign throughout training. Their gate defect is the time integral of the self-kick with the crossing sign. The exceptional nodes occupy a shrinking angular region and contribute to the stated error. An analytic lower bound for odd $N\ge101$ and outward-rounded enclosures on the remaining odd grids establish positivity. The original Gaussian sweep suggested a coefficient per grid point near 0.80 under a different initialization law. [Large-grid derivation and certificates](large_n.md)

For unconditional infinite-time expectations, $m/(N^6\log m)\to\infty$ suffices for $\sqrt m\,S_m(N)/N$ to tend to the displayed constant. The stronger condition $m/(N^8\log m)\to\infty$ gives absolute convergence of $\sqrt m\,S_m(N)-\kappa_{\rm mir}(N)$ to zero. Both results also hold at polynomial observation horizons beyond $C N^2\log m$ for sufficiently large $C$. The proof bounds interacting face tubes and residual tracking as the angular grid spacing decreases. On the rare draws where tracking fails, an explicit bound on endpoint growth is dominated by their probability. [Joint width and grid estimates](uniform-width.md) · [Endpoint growth with grid size](endpoint_growth.md)

## Where smoothness gives an upper bound

For a nondegenerate population Gram and bounded first through third activation derivatives, the smooth model has a deterministic $O_N(1/m)$ shift relative to its matching kernel slope at every deterministic polynomial training horizon. On typical mirrored draws this is a pathwise bound on the dynamical kernel motion. The kernel atom is even in the readout; its derivative along the initial force of a node is odd. The two members of a mirrored pair cancel at first order for the same realized residual. With ordinary initialization that empirical derivative is centered and has RMS of order $m^{-1/2}$, which suffices after a moment bound even when the residual and readouts are correlated. Global gate freezing admits the unconditional bound through infinite time. For mirrored squared ReLU a tube estimate gives the finite-horizon upper bound despite the kink in its second derivative. [Smoothness theorem and assumptions](smooth-theorem.md)

The proposed universal **unconditioned infinite-time** smooth theorem is false. There is a bounded $C^\infty$ activation with bounded derivatives and positive definite population Gram on the three-point grid for which the positive part of the paired endpoint difference has infinite Gaussian expectation. Tiny distant activation bands train exceptionally slowly, and interpolating them can require readouts large enough to overwhelm the probability of the initial draw. The two rates fit the same labels on the events that cause the divergence. Softplus-2 excludes this particular mechanism because its derivative is comparable to its value when the latter is small. Its unconditional infinite-time expectation remains a separate question. [Construction and lower bound](smooth_endpoint_counterexample.md)

## Scope of the inference

The predecessor's theoretical endpoint is a fixed $H_N$. In the population kernel the constant-mode residual there is $e^{-H_N\lambda_{0,\tau}}X$. Its exact paired slope uses $b_{\tau,N}(1-e^{-H_N\lambda_{0,\tau}})$ for each rate. For ReLU at $N=3$, the resulting correction to $c_N$ is about $-4.2\times10^{-115}$. It is negligible numerically but survives a literal fixed-$N$, $m\to\infty$ limit. An infinite-time coefficient must therefore use interpolation, subtract the finite-$H_N$ kernel slope, or specify a growing training horizon. For Softplus-2 at $N=7$, about 5.4% of the slowest population residual mode survives at $H_N$ for $\tau=1/2$. Each smooth run records the finite-horizon and residual-stopped endpoints. [Endpoint calculations](results/endpoint-check.csv)

A finite-width experiment can distinguish effects at the tested scales without establishing a limiting coefficient. The antisymmetric and i.i.d. coefficients correspond to distinct estimands. A sliding face contributes the **second** moment of the selected gate to the kernel diagonal. This term survives for the constant target even though its first-moment defect vanishes.

A necessary width threshold along growing $N$ needs a remainder estimate uniform on the putative transition scale. For example, $(N/\sqrt m)(1-e^{-m/N^4})$ has fixed-$N$ coefficient $N$ but approaches zero along $m=N^2$. We tested the actual transition regime on seven odd grids through $N=21$ at $m/N^2=2,8,32$, with 32 matched mirrored seed families. At $N=21$ the respective shortfalls were 0.166 [0.066, 0.266], 0.124 [0.098, 0.149] and 0.076 [0.068, 0.084]. Simply inserting those widths into the isolated-face formula gives 0.379, 0.189 and 0.095. [Matched critical-scale measurements](results/threshold-critical-summary.csv)

The gate geometry at that scale does admit an explicit joint limit. When $m/N^2\to c\in(0,\infty)$, a strictly positive fraction of actual neurons has changed at least two grid gates by any fixed time $T>0$. The displacement of the hidden angle is comparable to the spacing $\pi/N$ between gate boundaries. At $T=16$, $\tau=2$, the predicted limiting fractions at the three ratios are 1.089%, 0.278% and 0.0699%. The $N=21$ observations give 1.144%, 0.290% and 0.0709%. This establishes a transition in gate geometry. Whether the signed infinite-time shortfall stays bounded away from zero in the same limit remains open. [Critical-scale proof and snapshot comparisons](threshold-critical.md)

The half-power law concerns a specific trained mean for a shallow ReLU model. The signed expectation survives mirrored initialization, and it is absent to first order under global gate freezing or smooth flow with the stated endpoint conditions. Applying the conclusion to a prior perturbative theorem requires matching its activation regularity, parameterization, observable and time horizon. [Comparison with finite-width theory](related-work.md)
