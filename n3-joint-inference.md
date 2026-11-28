# Joint inference for the signed three-node contrast

The independent finite-network observations reject a pure inverse-square-root correction across the seven widths from 131,072 to 536,870,912. A free intercept, inverse-root term and logarithmic inverse-root term give **1.304641 [1.304466, 1.304822]**. An independently fitted power gives **1.304720 [1.304504, 1.304993]**. Both intervals cover 1.304715 and lie entirely within its ±0.05% band. An inverse-root plus inverse-width fit also describes these observations, with a lower intercept of **1.304401 [1.304282, 1.304523]**. No limiting coefficient entered these fits. The data resolve curvature and support the logarithmic calibration, while leaving the inferred limit sensitive to which subleading terms are retained. [Joint fits and window sensitivities](results-next/n3-joint-fits.csv)

## Families, observations and numerical correction

Each observation is the signed fast-minus-slow difference of the original centered coefficient estimators at the tight endpoint. The four independent cohorts contribute 416 amplitude families. The historical 12 families supply numerical step differences only. All rates, widths, integration steps and control variates belonging to one family retain the same bootstrap weight.

| Family IDs | Families | Width powers $p$ with $m=2^p$ | Physical step |
|---|---:|---|---:|
| 1000–1255 | 256 | 15, 17, 19, 21, 23 | 1/128 |
| 36–99 | 64 | 17, 19, 21, 23, 25 | 1/128 |
| 100–131 | 32 | 23, 25, 27 | 1/128 |
| 132–195 | 64 | 25, 27, 29 | 1/256 |

At each width we pool amplitudes in proportion to the number of families. For $p=15,17,19,21$ the primary time correction is twice the matched $h=1/256$ minus $h=1/128$ difference in the 12-family ladder. For $p=23,25,27$ an amplitude at $h=1/128$ receives the matched event-minus-Heun correction from 12, 18 or six families respectively. The 18 at $p=25$ comprise the original twelve and families 100–105. For the three $h=1/256$ widths the event check uses families 132–137. Event observations use the residual-projected endpoint at event step $1/32$. The finer event check at $2^{25}$ moved the coefficient by about $-8\times10^{-6}$ on the tested family. These intervals account for sampling of the measured signed corrections. They retain any systematic error shared by the reference integration. [Physical ladder](n3_step.md) · [Event checks](n3_event.md) · [Joint calculation](n3_joint_inference.py)

At each width the primary signed time correction is negative. For $p=15,17,19,21,23,25,27,29$ respectively the corrections in units of $10^{-6}$ are −77, −108, −92, −114, −111, −91, −77 and −56. The four largest corrected means are 1.298508, 1.301499, 1.302866 and 1.303682. The last mean has a 95% interval [1.303586, 1.303781] for the finite-width quantity. Using the physical ladder throughout the $h=1/128$ widths up to $2^{25}$ changes the seven-width free-logarithm intercept by $+0.0000023$. [Width means and signed numerical changes](results-next/n3-joint-widths.csv)

## Inference and signed residuals

For each independent stratum $s$, let $z_{si}$ collect family $i$'s amplitude and correction contributions to all eight width means, including its pooling weights. Then the estimated covariance of the vector of corrected means is $\sum_s\operatorname{Cov}_s(z)/n_s$. The six-family event subsets and the remaining draws in those cohorts form distinct strata. A correction shared by multiple amplitudes has the same bootstrap draw wherever it enters. We used 7,999 family resamples and multiplied the centered bootstrap mean increment in each stratum by $\sqrt{n_s/(n_s-1)}$ so that its conditional variance equals the usual sample-mean variance. Generalized least squares uses the full covariance, frozen across resamples. For the fit-adequacy check, recenter the bootstrap observations at the fitted curve and refit every draw, including any free exponent. The table gives pointwise percentile intervals and descriptive, unadjusted bootstrap goodness-of-fit probabilities. [Covariance and correlations](results-next/n3-joint-covariance.csv) · [Signed residuals for each width](results-next/n3-joint-residuals.csv)

Write $e=m^{-1/2}$ and $l=\log(1/e)$. The main seven-width results exclude the smallest added curvature width, $2^{15}$. Each model has a free intercept.

| Terms added to intercept | Intercept [95%] | Fit $p$ |
|---|---:|---:|
| $be$ | 1.304270 [1.304166, 1.304378] | <0.001 |
| $be+ce^2$ | 1.304401 [1.304282, 1.304523] | 0.230 |
| $bel$ | 1.304622 [1.304508, 1.304742] | 0.865 |
| $be+cel$ | 1.304641 [1.304466, 1.304822] | 0.773 |
| $be+Lel$, fixed annular $L$ | 1.304745 [1.304641, 1.304853] | 0.567 |
| $bm^{-\gamma}$ | 1.304720 [1.304504, 1.304993] | 0.711 |
| $be+cel+de^2$ | 1.304630 [1.304365, 1.304886] | 0.616 |

Across all seven specifications the envelope of the primary-window 95% intervals is [1.304166, 1.304993]. It contains the reference, fits inside the relative-equivalence band [1.304063, 1.305367], and rounds throughout to 1.30 at three significant digits. This envelope includes the pure inverse-root and quadratic fits that individually exclude the reference. It describes uncertainty over the stated models under their finite-window assumptions. Starting at $2^{19}$ the envelope [1.304202, 1.305006] still fits inside the relative band but straddles the decimal rounding boundary. Starting at $2^{21}$ the four-parameter fit takes the envelope below the lower equivalence limit. [Model-specific bounds](results-next/n3-joint-fits.csv)

With the free logarithmic term, $c=-2.299$ [−3.165, −1.446]. The independent circle calculation gives $L=-2.9424$. Adding $de^2$ broadens the logarithmic coefficient interval to [−4.356, 0.079]. The free-power estimate is $\gamma=0.425$ [0.395, 0.450] over the historical search range [0.035, 1.800]. In the pure inverse-root fit the signed residual at $2^{17}$ is +0.006800 and that at $2^{23}$ is −0.000598, or +3.68 and −3.08 marginal standard errors. [Annular calculation and its scope](n3-log-audit.md) · [All residuals](results-next/n3-joint-residuals.csv)

The free-logarithm intercept is 1.304670 [1.304517, 1.304828] using all eight widths and 1.304644 [1.304446, 1.304841] starting at $2^{19}$. Starting at $2^{23}$ gives 1.304517 [1.304164, 1.304876]. Starting at $2^{25}$ leaves three observed widths for three free parameters and gives 1.304764 [1.304171, 1.305366]. A fit with zero residual degrees of freedom has no shape test at observed widths. At that cutoff the free-power interval expands to [1.304206, 1.307984]. [Window comparisons](results-next/n3-joint-fits.csv)

The quadratic model consistently excludes the reference in each overidentified window starting at $2^{15}$ through $2^{23}$; the corresponding fit probabilities range from 0.114 to 0.512. Deleting any one of the seven primary widths still gives an intercept whose interval excludes the reference, with retained-set fit probabilities from 0.155 to 0.499. The prediction error for each deleted finite-width measurement admits zero on a matched bootstrap. The just-identified highest three-width quadratic gives 1.304587 [1.304271, 1.304902] and covers the reference. Thus the disagreement with the overidentified quadratic fit is visible in the extrapolation, even where finite-width checks cannot distinguish it. [Quadratic deletion checks](results-next/n3-joint-quadratic-deletions.csv)

## Independent finite-width forecasts

For the 537M check we removed all 64 families 132–195 and all of their time corrections from the fitting data. The remaining 352 independent amplitude families train the curve through $2^{27}$. This is retrospective cross-validation with a disjoint test cohort. In the primary window, the observed-minus-predicted corrected 537M difference is +0.000348 [0.000043, 0.000619] for pure inverse root. It is +0.000084 [−0.000249, 0.000389] for the quadratic, −0.000133 [−0.000513, 0.000218] for the free logarithmic model and −0.000176 [−0.000600, 0.000191] for the free power. These prediction intervals combine the training uncertainty with independent uncertainty on the measured holdout mean. [537M forecast errors](results-next/n3-joint-holdout-537m.csv)

The same joint fits through $2^{29}$ supply forecasts of the time-corrected finite quantity at $2^{31}$. For the seven-width primary range they are 1.304031 [1.303927, 1.304137] for the quadratic, 1.304127 [1.304008, 1.304249] for the free logarithmic model and 1.304144 [1.304022, 1.304284] for the free power. Commit `630b198` archived all predictions before using any $2^{31}$ outcomes. These training-only intervals are distinct from the registered physical-step forecasts based solely on the previous 64-family cohort. [Archived joint forecasts](results-next/n3-joint-forecast-2b.csv) · [Independent validation design](n3-2b-design.md)
