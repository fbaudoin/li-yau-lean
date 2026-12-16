# How the Li–Yau proofs fit together

Start with the [23 fixed-space statements](../LiYau/MainTheorems.lean),
the [two uniform results](../LiYau/AcrossSpaces.lean#L351) and the
[manuscript comparison](MANUSCRIPT.md). This guide explains the main implications.
The arrows show mathematical dependencies. They omit many intermediate lemmas.

```mermaid
flowchart TD
  F["Complete intrinsic form and kernel"] -->|assume LY| L["Kernel LY at scale R"]
  L --> A["A · volume, Gaussian bounds, Poincaré"]
  A --> B["B · gradient estimates"]
  L --> W["Doubling + weak gradient smoothing"]
  W --> I["Doubling + Poincaré + Cheng–Yau"]
  I --> W
  B --> G["Doubling + Gaussian gradient"]
  G --> W
  B --> Q["Doubling + first power"]
  Q --> Q2["Doubling + quadratic"]
  Q2 --> W
  W --> P["Weak Harnack + Poisson"]
  P --> H["Same-point H and local G"]
  H --> D["Regular local LY"]
  D --> L
  W --> U["Weak local LY"]
  L --> T["Positive solutions on strips"]
  V["Lie geometry + polynomial growth"] --> Z["Zero defect"]
  Z --> E["E · time-independent gradient bound"]
  B --> E
```

The first arrow fixes the setting and **assumes** the displayed kernel
inequality for the forward implications. The standing assumptions alone do
not imply it. In the reverse direction each of the other conditions starts
with the same standing assumptions.

## 1. Construct the analytic objects

[Form.Weak](../LiYau/Form/Weak.lean) and [Form.Dirichlet](../LiYau/Form/Dirichlet.lean)
encode the form, graph norm and local tests. Work on the compact core first,
then extend energies and pass to local representatives. The [intrinsic
metric identity](../LiYau/Form/IntrinsicMetric.lean) controls slopes and
yields the [compatible energy structure](../LiYau/Form/IntrinsicEnergy.lean).

A useful distinction when inspecting a proof is between a structure **taken
as input** and one **constructed inside the proof**. For example, the
Gaussian estimate in [Form.IntrinsicA](../LiYau/Form/IntrinsicA.lean) builds
the gradient and Gaussian structures and transfers LY to the positive-time
kernel. Its caller supplies neither of those structures. The scope of the
release theorems is determined by their signatures and the constructors
used in their proofs. The [route audit](../tools/CheckRoutes.lean) traverses
both types and proof terms within the project.

## 2. Derive A and B

* Integrate the differential estimate along space-time paths to compare
  kernel values. The [Harnack equivalence](../LiYau/HeatKernel.lean) and
  [first moment estimate](../LiYau/Moment.lean) underpin conservation
  and volume control. Compare the explicit powers in [Form.IntrinsicA](../LiYau/Form/IntrinsicA.lean).
  [Form.EntropyRate](../LiYau/Form/EntropyRate.lean) controls the actual
  limsup by comparison with the volume of a fixed ball from below.
* Lower and upper heat bounds have different proofs. Keep the ε loss in
  the upper bound. [Form.IntrinsicAP](../LiYau/Form/IntrinsicAP.lean) passes
  from measurable representatives and integral bounds to the normalized
  same-ball Poincaré statement. This includes the endpoint q = 1.
* The [logarithmic derivative estimate](../LiYau/LogTimeUpper.lean) and
  [gradient estimate](../LiYau/GradientGaussian.lean) lead to B(a).
  For Corollary 4.6, [Form.Score](../LiYau/Form/Score.lean) converts the
  logarithmic bound to the paper's square-root estimate. For the gradient
  in Lemma 2.5(a), see [KernelGradientVersion](../LiYau/KernelGradientVersion.lean).
  The proof of B(b) uses a weighted estimate and extends from bounded
  core data to the full domain. Inspect the approximation and subsequence
  argument in [Form.IntrinsicBF](../LiYau/Form/IntrinsicBF.lean). The input
  gradient stays inside the heat integral.

## 3. Track constants through C and D

Fix one positive R. In the forward direction take Λ = A/R². In each
uniform statement the same constants must work for all R in the family.

For the dependence on the space, [ScaleTest](../LiYau/AcrossSpaces.lean)
packages a space, form, kernel and positive radius. Fix input constants
and collect every test that satisfies the chosen hypothesis with those
constants. [CD_family](../LiYau/AcrossSpaces.lean#L357) chooses output
constants for that entire set. In particular the Gaussian-to-smoothing
implication uses the same [annular sum](../LiYau/RevVol.lean) for all tests
with the same input bound. In the reverse direction from D(a), a radius
loss α contributes the factor 1/α² to the defect.

| Implication | How to check quantitative dependence |
|---|---|
| C(i) → (iii) | [LY_uniform_wbe](../LiYau/Form/UniformLY.lean) takes the maximum of 1, the volume cost at ratio 2 and √(2A). The defect contributes 2√A in the volume cost. |
| C(iii) → (ii) | [wbe_to_elliptic](../LiYau/Form/UniformII.lean) takes the maximum of the original constant, wbePIConstant and twice the square root of reverseCost. |
| C(ii) → (iii) | [elliptic_to_wbe](../LiYau/Form/EllipticWBE.lean) supplies ellipticCost. [Form.TheoremCD](../LiYau/Form/TheoremCD.lean) retains doubling by taking a maximum. |
| C(i) → (iv) → (iii) | [ThmC2](../LiYau/ThmC2.lean) bounds Λt by A at short times. [Form.GGBRows](../LiYau/Form/GGBRows.lean) constructs the row bounds from the gradient assumption. [ThmC3](../LiYau/ThmC3.lean) uses the convergent series in [RevVol](../LiYau/RevVol.lean), whose terms depend only on the two input constants. |
| C(i) → (v) → (vi) → (iii) | [Form.UniformC](../LiYau/Form/UniformC.lean) uses C exp(CA) for the constant C from Theorem B, squares the first-power bound, then uses the maximum of C and C/√2. |
| C(iii) → D(a) | [Weak Harnack](../LiYau/Form/WBEElliptic.lean) and [Poisson](../LiYau/Form/WBEPE.lean) work at the original scale. D_essential uses α = 1, H = max(1, phiCost) and E = max(1, 4 interiorCost). |
| D(a) → D(b) at reduced scale | [HG_of_PHI_PE](../LiYau/Characterization.lean) uses b = 3, η = 1/8 and gradient cost 8EH(1+theta0(3,H)). |
| D(b) → D(c) | [HG_locLY](../LiYau/TheoremD.lean) uses δ = max(1,9G²) and A = δ(4 theta0(b,H) + 16b²). The parameter η supplies a positive interior radius. |
| D(c) → C(i) | [local_to_LY](../LiYau/Form/UniformD.lean) applies the cylinder inequality to kernel sections and takes 4A. Starting from D(a) at αR uses 4A/α² at R, as in [Form.UniformHub](../LiYau/Form/UniformHub.lean). |

For C(ii), [harmonic_log_local](../LiYau/Form/ChengYau.lean#L46) applies weak
Harnack on patches throughout 2B. On each patch the logarithm of the strictly
positive continuous representative is in the local domain by the chain rule.
Agreement almost everywhere transfers this fact to the original representative.
The estimate on B follows separately. In the converse,
[elliptic_to_wbe](../LiYau/Form/EllipticWBE.lean#L74) uses just the gradient
bound. This gives [the equivalence at fixed cost](../LiYau/Form/EllipticWBE.lean#L89)
between the two formulations under doubling and Poincaré.

This cycle also explains why using conditions (iii)–(vi) without their
volume hypothesis is dangerous. The [Gaussian line](../LiYau/OU/Counterexample.lean)
has gradient control but lacks uniform local doubling.

## 4. Pass to weak solutions

For local solutions, [Form.ClassLift](../LiYau/Form/ClassLift.lean) uses a
cutoff equal to one on a smaller patch. D_regular proves the other direction
by composing a smooth form lift with a continuous linear multiplier.
[Compact.Cylinder](../LiYau/Compact/Cylinder.lean#L109) proves Proposition 5.3
on one compact cylinder. The hypotheses on subcylinders apply to both the
solution and the shifted derivative. The compact window supplies the form
lifts for the time integral without assuming completeness of the space. The
[weak transfer](../LiYau/Form/WeakLocalLY.lean) produces a measurable logarithmic
density. D_weak chooses one pair of constants before both conclusions.
[hub_costs](../LiYau/AcrossSpaces.lean#L373) uses one pair for these bounds
and the kernel estimate in Proposition 5.5.

For a positive strip solution, [Form.PositiveTrace](../LiYau/Form/PositiveTrace.lean)
provides a unique initial measure. [Form.TraceRegular](../LiYau/Form/TraceRegular.lean)
identifies a single regular representative, including on an infinite horizon.
This route yields each positive time slice. The local weak conclusion alone
would only yield almost every time.

## 5. Apply the result to Lie groups

[Lie.Hormander](../LiYau/Lie/Hormander.lean) turns the algebraic bracket condition
into generation. [Lie.GroupTheorem](../LiYau/Lie/GroupTheorem.lean) obtains
finite defect. In [Lie.Polynomial](../LiYau/Lie/Polynomial.lean) polynomial
growth yields all-radius doubling, leading to zero defect and a uniform
gradient bound. [Lie.GroupGradient](../LiYau/Lie/GroupGradient.lean) distinguishes
smooth pointwise and form-domain almost-everywhere conclusions.
[CarnotTheorem](../LiYau/CarnotTheorem.lean) constructs costs using the
homogeneous dimension of a stratification. The converse growth result is
in [Lie.Characterization](../LiYau/Lie/Characterization.lean).

## 6. Check a concrete case and the historical boundary

[ThreePageTest](../LiYau/ThreePageTest.lean) takes N = 3 and d = 1 in the
book construction. The pages are two-dimensional. The optimal coefficient is
(3−1)² = 4. At A = 10 and Λ = 0 the same example satisfies the five other
conditions of C and all three of D at every radius.

[Book.Family](../LiYau/Book/Family.lean) varies the number of pages (two or
three), the dimension of each page (one or two) and the positive radius.
`sample_bound` supplies the common pair (10, 4). To see optimality,
`sample_optimal` restricts to three half-planes and lets the radius vary
over all scales. The resulting zero-defect bound forces δ ≥ 4.

[PoissonCompatibility](../LiYau/PoissonCompatibility.lean) proves two
obstructions using the empty open set. Arbitrary replacement there conflicts
with global Borel measurability on a nontrivial geodesic space. A separate
conflict persists if a LinkKernel accepts every local regular extension.
The Borel replacement rule resolves only the first conflict. The release
uses the intrinsic form proofs, and the historical one-point model should
never be used as evidence for the nontrivial case.
