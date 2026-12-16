# Spatially varying fields and the continuum equation

16 December 00:53 UTC. Working plan. The use of signs needs a separate argument. H is a fixed nonnegative compactly supported Lipschitz function on R^4. Let L→∞, s_L=L²/χ→s≥0 and J_L=2 b_* log L. The physical field is h_y = √J_L L^−3 H(y/L). The response u_L(x/L)=L M(x,h)/√J_L should converge to
$$ u = K_s * (H - u^3/9), \quad
(s-\tfrac12 D_*\Delta)u + u^3/9 = H.$$
The normalisation is set by the scaled equation of state because J_L g→1/3 for 0<s<∞. The limit of the log Laplace transform divided by J_L would be the nonlinear variational pressure. In particular the quartic action with the full continuum propagator would be derived at moderate-deviation scale, not only as a Taylor coefficient. The procedure below gives a candidate proof for nonnegative H. Need a rigorous version.

## Subcritical scale with 0<s<∞

Let D be an arbitrary subgraph, h0=√J_L L^−3, Y_y=H(y/L), and 0≤v≤h0. In the pressure increment d_p(P;vY), both terminal weights in the double integral become Y_y/χ instead of 1/χ. These are bounded multiples of the old weights and can be read from the same exterior tests, except on negligible terminal events. All bounds on changing the graph apply using h0 times a fixed constant. After moving roots to p+a,p+b replace M(p+a;vY), M(p+b;vY) by M(p;vY) by Lipschitz translation, at cost negligible on the indicated scale (max covariance row ≤χ). Uniformly in p the one-site estimate becomes
$$
E_{\mu_p}|d_p(P;vY)-\tfrac12 U_j(P-p) M(p;vY)^2 | ≤ C h0²χ² η/B .
$$
Here η=H_j/T at j+400H_j=T/2. In fact the right side may be multiplied by a decaying envelope in |p|/L by restricting the two terminals, but this is not necessary.

For K ending at a weighted terminal, let the first endpoint x be summed on a macroscopic compact set A with 1/L^4. After summing p the preceding estimate still works, multiplying by χ. Indeed the new law at p is the triple (P,X,Y) with the two terminal labels from the switched arms, marked at p. For |p|≤L T^δ restrict the old first terminal to A and then ignore it. There are O(L^4 T^{4δ}) such p, with δ small, so T^{4δ} η→0. For larger |p| use crude bound d_p≤C h0²χ² from the one-site formula and the mass of X∈A, summing the far tail by high uniform moments of G/χ. Similarly, square the centred sum of U_j(K-p)-w(j) over p∈K against the bounded deterministic multipliers M(p;vY)^2/(h0 χ)^2. Translate a mark as before retaining the restriction on the first endpoint as one of the two marked terminals. At all p inside the above radius the distant part of the remaining sum is an exterior test independent of the centred local functional to negligible error. The cap is the same, and the terminal indicator can be read from exterior counts, up to negligible terminal events. Nearby marks cost O(r_20²/χ). The outside p first estimated by Cauchy with a high-moment tail for X. Thus
$$
 L^{-4}\sum_{x\in A} E_{W^{x*}}\left|2R(K;vY)-g\sum_{p\in K} M(p;vY)^2\right|=o(1).
$$
For the final transform use |e^{-r}−e^{-r'}|≤|r−r'| on nonnegative arguments. Thus τ_{vY}/χ applied to Y in normalised L¹ agrees up to o(1) with the H_1 operator below, by symmetry in the two ends and restriction of Y to A. All estimates uniform in v.

## A multiplicatively weighted transform

For a potential V:Z⁴→[0,C] summable define
$$ H_\lambda(x,y)=\chi^{-1}\sum_K W^{xy}(K)\exp(-\lambda \chi^{-1}\sum_{z\in K} V_z). $$
For λ∈[0,1] this is symmetric and nonnegative, row sums ≤1. In the norm summing absolute values of all entries,
$$
 \|H_\lambda'+H_\lambda V H_\lambda\|_1\lesssim η \sum_z V_z.
$$
Indeed insert the marked site z by differentiating. The resulting measure of the two terminals on the common-root law with exponent of the whole sum cluster differs by O(η) in total variation from the product of the two exponentially weighted supplemented laws. Move the roots apart as for L_0, observe membership at all far sites and use that the total mass of the exponent inside r_90 is negligible in expectation. On disconnection at separated roots dominate the disjoint product and both have mass at least 1-O(η). Thus the exponent factors. Restore the original roots for the two independent supplemented arms one by one, using the exterior version of the same detection. The arbitrary test of the endpoints is preserved up to negligible mass. No translation of V is necessary.
Put D=H_\lambda−H_0+λ H_0 V H_\lambda. Then D'=−D V H_\lambda+(I+λ H_0 V)(H_\lambda'+H_\lambda V H_\lambda). Gronwall in the absolute sum norm gives ∥D∥_1≤C η∑V_z. This avoids the need for any positivity assertion for the inverse of the spin correlation matrix.

Take V_z=g χ M(z;vY)^2=(g J_L/s_L) u_L(z;vY)^2, nonnegative bounded and with sum O(L^4) by Young's inequality. Thus H_1Y+(1/s_L)(G/χ)(gJ_L u_L² H_1Y)≈(G/χ)Y, in normalised ℓ¹. Replace H_1Y by (τ/χ)Y and use
$\partial_a u_L(a)=s_L^{-1}(\tau_{ah0 Y}/χ)Y$
for u_L at fields a h0 Y, a∈[0,1]. Integrating gives the discrete nonlinear equation
$$
 u_L + (g J_L/(3s_L))(G/χ)u_L^3 = s_L^{-1}(G/χ)Y +o(1).
$$
The function u_L is bounded by the linear response and has uniform Lipschitz estimates from field translations. The kernels tend in rescaled ℓ¹ to K_s times s. Compactness and passage to the limit give the equation. Uniqueness by the positive quadratic form or elliptic maximum principle, tails by the linear bound.

## Critical comparison

If s_L→0 including β=β_c, take a comparison at β' with L²/χ'=ε. The magnetisation difference for fields h0 Y is bounded above by (G°−G_β')h0Y via the positive bond response. This difference divided by √J_L/L tends to at most ∥(K_0−K_ε)*Y∥∞ on compact sets, vanishing as ε→0. The field normalisation J_L has no temperature dependence. The limiting positive solutions are dominated by K_0*Y and their cubes by (K_0*Y)^3, integrable in four dimensions. Thus the massless limit also solves the equation. The pressure follows by integration. The limit of covariance measures should follow via differentiation by chords as a positive form on the interior of the cone, or direct use of the resolvent.


## A stronger uniform proof (00:56)

There is no need to truncate or average over x. A mark in the cluster with a fixed first endpoint x, translated to zero, gives precisely the joint law of P and its terminals X,Y in μ0. The position of the mark was p=x−X. Thus the summation in x is unnecessary for the first pressure bound, provided the estimate on d has an envelope for all sources f having the same bounds and translation modulus. The proof gives such an envelope. The common error on a good P in the upper estimate is independent of the test, and the lower estimate uses the difference of the total masses between the two measures before any test. The passage to full magnetisations is bounded by the same deficits whatever f. Likewise the centred second moment for b(p) any bounded multiplier uses the identity
$$
E_{W^{x*}}(\chi^{-1}\sum_{p\in K} b(p)f_p(K))^2 =
\chi^{-1}E_{\mu_0} f(P)b(x-X) \sum_{q\in P} b(q+x-X)f_q(P).
$$
The endpoint X can be read in the exterior. Hence the same argument proves the bound uniformly in x.

Similarly the total variation estimate of the marked kernel at z holds with a single positive majorant on (X-z,Y-z) of mass O(η) independent of V and λ. To see this explicitly, for each step bound absolute errors tested with indicators of the two endpoints by a measure on those endpoints. The errors in volume use the sum of the discarded pieces over the region close to the moved roots, pre-averaged with these indicators. The errors in transferring the roots for a fixed exterior test use the variation measure on the exterior counts, pushed onto the two terminal labels. On disconnected clusters use the disjoint-product comparisons as positive measures. All bounds are translation invariant. Thus after summing over z for each fixed x the ℓ∞→ℓ∞ norm (largest absolute row sum) of H'_λ + H_λ V H_λ is O(η) for all bounded nonnegative V, and so is the resolvent error by Gronwall. This also applies to the constant V case and subsumes both the scalar cluster transform and the uniform-field Fourier comparison. The argument can even be presented as an approximation in total variation of the law of the two marked endpoints and their clusters restricted to a common exterior set. Required control of a complicated order is then only over the two small regions.

