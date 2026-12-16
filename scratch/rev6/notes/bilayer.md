# A bilayer bound on the size of a supplemented source component

16 December, 01:13 onward, alternate derivation. The manuscript's tangent-number estimate is sufficient on its own. This route aims at genuinely exponential moments. All graphs below are finite first, and all couplings in the original graph are nonnegative.

## An exact change of measure

Use two replicas with coupling l_z ≥ 0 on the rung z. Let F_D(l) be the log of
E_D^⊗2 exp(∑ l_z σ_z σ'_z).
Write H^+, H^s, H^d for the sum, same-layer and different-layer correlations of the two-layer graph, with H^+ = H^s + H^d. Then
\[
 H^+(x,y) = \sum_K W^{xy}_D(K)
  \exp\{\sum_{z\in K} l_z - F_D(l) + F_{D-K}(l)\}.
\]
Expand the duplicated spins with r=(σ+σ')/2, t=(σ−σ')/2 as in eq:cjn. Now we use the r-component from the insertion 2 r_x r_y. Every site it contains has σ=σ', giving exp(l_z), and all outside spins contribute the paired partition functions on the complement. The zero-field binary cycle count gives exactly the claimed W. For x=y include the isolated vertex.

With L the diagonal rung matrix, \(H^+\le G_D+ G_D L H^+\), \(H^d\le G_D L H^+\). Switch the two endpoints when the path stays inside the first layer of the graph enriched with a sourceless copy of that layer, and count all eligible first exits otherwise. Equivalently integrate the derivative \( (H^+)'\le H^+ L H^+\) along the scalar multiple of l. For any K,
\[
 0 \le F_D-F_{D-K} \le 2\sum_{v\in K}\sum_x l_x H^+(x,v) H^d(x,v).
\]
Indeed interpolate the rungs from zero and apply the ordinary site-deletion bound in the bilayer to the correlation between the two copies of x, bounding each leg by its value at the final strength. There are two sites to delete per v.

## Radial majorants and a triangle

In the subcritical lattice, use a finite subgraph D with reduced bonds. For R≥1 let s=S_R and f_z=(1+|z|/R)^−3. Put
\[
 H(z)=\sum_{k\ge0}2^{-5k} G(\lfloor2^{-k}|z|\rfloor e).
\]
Then G≤H≤C/(1+|z|)^2. H is radial in the max norm, decreasing and doubling (H(u)≤32 H(v) if |v|≤2|u|). Its sum up to radius r≥1 is at most C S_r. For the latter, the contribution of one term after summing without its coefficient is bounded by C 2^{4k} S_r by MMS and the shell comparison \(G(ne) \le G(z)\) on |z|≤n/4. More explicitly partition the n values into dyadic groups and count them on the shell of radii (2^{j−3},2^{j−2}] for n in [2^j,2^{j+1}), treating n<8 separately.

Therefore sup_y ∑_x H(y−x) f_x ≤ C s by radiality and the inequality \(S_L \le C (L/R)^2 s\) for L≥R. Also \(\sum_x H(y-x)f_x H(x-z) \le C s H(y-z)\) by splitting at half the distance.
There is a triangle estimate
\[
 T(v):=\sum_{x,y} f_x f_y H(v-x) H(x-y) H(y-v) \le C s f_v .
\]
For |v|≤4R split into dyadic boxes of maximum radius L≥R. One weight costs C (R/L)^3, and the unweighted sum inside each box is bounded by the cube of the 3/2 norm of H on Λ_{6L}, hence by C S_L. Indeed split ∑ H^{3/2} at √(S_L). The inner sum is bounded by C √(S_L) by infrared decay. Outside the split keep one H and bound the other half-power by C/√(S_L). The convolution inequality is Young or Hölder applied to the geometric mean of three products with factors H^{3/2}. Now sum geometrically. If d=|v|>4R and |x|,|y|>d/4, do the same from radius d, with an additional factor C f_v on the smaller weight's partner. This gives C s f_v²(d/R)²≤C s f_v. When |x|≤d/4, H(v-x)≤C/d² and either |x-y| or |y-v| is at least d/4, so one more factor costs C/d². The remaining H summed against f_y costs C s uniformly in the other endpoint. Sum f_x over |x|≤d/4 at cost C d⁴ f_v. This also handles small |y| by symmetry.

Take any 0≤l≤a f/s with a a fixed small constant. Neumann iteration gives H^+(x,y)≤C H(x−y), since each extra H L factor costs at most C a, and the residual tends to zero by the row-sum estimate. Thus \(H^d(x,y)\le C\sum_z H(x-z)l_z H(z-y)\). Hence
\[
 F_D-F_{D-K}\le C a^2 s^{-1}\sum_{v\in K} f_v .
\]
For l=a f/s and small fixed a this can be absorbed in the exponential. We get
\(\sum_K W_D^{xy}(K)\exp(c s^{-1}\sum_{K} f)\le C H(x-y)\).
For weighted terminal 1/χ the result is uniform in x since ∑ H≤C χ. Passing to full-lattice limits gives an exponential moment of |K∩Λ_R|/S_R at fixed positive parameter for every R with uniform bound. Sending R to infinity gives an exponential moment of |K|/χ. For the latter one may use the constant potential a/χ directly since ∑ G*G*G at displacement zero is at most Cχ by the same 3/2 estimate.

## Tilt or arbitrary distant terminals with bounded response

In the gap estimate suppose h≥0 and G(·,h)≤C₀ up to radius 2M, |p|≤R, M≥16R, s≥R²/(C log(2+R)). The terminal weight h can be unbounded elsewhere. Use l=a f/s only on Λ_{M/8}, zero elsewhere. Then H^+(p,h)≤C by the resolvent inequality in the other order and the row bound. The missing negative term for K extending beyond the support of l admits the following control.

First remove all sites outside Λ_M at cost at most
\(C L(M) M^{-2}\sum_{x}l_x\le C L(M) \log(2+R) R/M\)
in F. Indeed the difference of ordinary two-point functions on Λ_{M/8} is bounded by \(C L(M)/M^2\) by the exit bound, even with strong reductions in D. For the perturbed graph, write D^c here for D cut to Λ_M. Interpolate in the scalar multiplying l. For every entry of the correlation matrix with indices in the support, the derivative of the difference on the two graphs is bounded above by the difference of the two products in the Lebowitz inequality, since the subtracted fourth cumulant interaction increases with the graph by eq:cjnH. More precisely each vertical edge ij contributes l_i times
\[
   H_{xi} H_{jy}+H_{xj} H_{iy} -
   H^c_{xi}H^c_{jy}-H^c_{xj}H^c_{iy}.
\]
Here H denotes a bilayer entry with layer indices, not the radial majorant. Taking the supremum over x,y on the indicated support, the resulting derivative bound is at most C a times the supremum difference by the row-sum estimate. Gronwall controls this difference by a constant times its initial bound. Integrating against the rung strengths gives the claimed F cost.

Next remove K within Λ_M using the triangle estimate. Up to the preceding deterministic cost, the loss in F is bounded by half the positive exponent on Λ_{M/8} plus C a² times
\(D_K=s^{-1}\sum_{v\in K, M/8<|v|\le M} f_v\).
Under the mass with endpoints p,h, E D_K ≤ C R/M by the single visit identity, the terminal assumption and the bound on S_M. On D_K≤1 the missing term can be absorbed into the constant in the exponential moment provided \(L(M)\log(2+R) R/M\le1\). On D_K>1 the first moment restricted to that event of V=|K∩Λ_R|/s is O((R/M)^{1/2}) by the second-moment estimate (two visits) and Cauchy–Schwarz. Therefore
\[
 \sum_K W_D^{p h}(K)(V-b)_+\le C e^{-c b}+C(R/M)^{1/2}.
\]
This applies uniformly to the tilted endpoints and allows the parameters K=δ^{1/3}, k=floor(K²), cap K and per-marker weight 1/K, when one seeks an error exp(−c δ^{1/3}). Keep this improvement separate from the simpler argument in the main text. It is an option for removing the overhead in the exponent of the logarithmic gap.

## Remaining questions

* Whether the k-visit inequality with coefficient one is true on arbitrary graphs is not settled by this argument.
* The resolvent for a killed source component in field_transfer.tex already yields the law of the total size. Coupling the two estimates gives convergence on a complex neighbourhood of zero. The geometric range and the single-current (unsupplemented) occupation require different arguments.

