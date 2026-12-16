# Optional constant-one version and signed fields, 16 December

Proposition A.3 of Aizenman–Duminil-Copin suggests trying a k-step
random walk upper bound. In the main text the bound is established
with a constant depending on k. The stronger constant-one version
here is a separate conjecture. Subgraphs can be finite.

Let P_w f(D) denote deletion of C_w in a double sourceless current
averaged on the remaining graph, with the identity operator if w is
already missing. The operators P_w commute and are idempotent by
exposing only the clusters that are needed. Set L_w=I−P_w.
Then L_A G(x,y) equals the unnormalised visit mass for all sites in A.
Indeed the P factors impose nonvisits, then use inclusion–exclusion.
Thus L_z G(x,y)=G(x,z)G(z,y). The elementary product rule is
L_z(fg)=(L_z f)g+f(L_z g)−Γ_z(f,g), with Γ_z=E[Δf Δg] under
deleting a common C_z. It would suffice to have
L_Z Γ_v(G(x,u),G(u,y))≥0 and a similar extension for products.
The exact solution via iterating the product rule would require this
property also for irreducible terms such as Γ_v on partial chains.
Individual components of the expansion do not necessarily have the
required sign. If K,L are prescribed supports of two marked masses,
their product on D factors as Z_{D-K-L}²/Z_D² times a constant and
Z_{D-K}² Z_{D-L}²/(Z_D² Z_{D-K-L}²). On a star u with leaves v,w,
take K=L={u}. The last ratio is (1−t_v²)(1−t_w²) where t is tanh
coupling. The v,w difference of this ratio alone is positive, so
a proof comparing both clusters separately cannot freely discard it.

For f=G(x,u), g=G(u,y), there is a more useful representation
Γ_v(f,g)=∑_K W^{xy}(K) A_K(u,v)². For a fixed K, P_w applied to
this sum replaces A_K^D(u,v)² by its mean on D−C_w with C_w sampled
on D−K, counting as zero if w∈K. Superharmonicity of this square
would prove the three-visit case. No proof yet. On 50,000 random
7-vertex graphs exploratory numerical tests found no clear violation
of the superharmonicity, which can be equality at a separated K.
The conjecture is nontrivial as A_K can increase on shrinking D.

Exact identity in a special case. If the comparison changes an
existing G(u,v) to 1 by wiring u,v, the increment is 1−G(u,v) and
\[
 E[1_{\{C_w\cap\{u,v\}=\emptyset\}}(1−G_{D-C_w}(u,v))²]
  =(1−G_D(u,v))²−(G_D(u,w)−G_D(v,w))² .
\]
More generally, for an assignment η on A, let p_D(η)=P_D(σ_A=η).
Then
\[
 E[1_{\{C_w\cap A=\emptyset\}}p_{D-C_w}(η)^2]
   =p_D(η)^2 (1−E_D(σ_w|σ_A=η)^2).
\]
In the two-replica expansion, the right side is the unconditioned
expectation of twice the square of the antisymmetric spin at w with
both replicas pinned at A. Its antisymmetric component cannot meet
A, and off it the two likelihood factors give exactly the left side.
The special case takes u and v distinct with η=(+,−).
This identity is the pinned limit of the real-covariance identity.
It applies also to arbitrary signs of η. It is not a comparison of
tilted probabilities pointwise on each component.

The first exploratory sweep of 200,000 graphs in checks/chain.cpp at
7 vertices produced 14 apparent violations for the ratio (none above
the absolute tolerance). checks/sharp_chain.py recovers the first
tree and a 3-cycle augmentation, or can be run on the full log
with the tiny denominators included. All 14 examples satisfy the
stronger split into two disjoint lists of marks at each first mark,
by exact rational Walsh sums after rationalizing the input tanh to
20 decimals. The first actual/chain ratio is 0.0623234. The apparent
problem arose from cancellation in the connected-component
subtraction, of absolute size 10^−19.

## A possible analytic method for sign-changing fields

For h real and Y≥0 consider f(g)=arg Z(g+iY), using the continuous
branch. If
 |f(g+a)−f(g−a)| ≤ 2 f(a) for any a≥0,
then a dimension induction controls the imaginary part of the
effective field at any vertex, by taking a equal to its incident
coupling vector. This would give a zero-free tube at arbitrary
signed g if Y lies in the pure imaginary region connected to zero.
One would still need the correct order of the first imaginary zero.
The separate monotonicity of the Ursell coefficients with the
couplings does not give these two assertions. At a fixed site the
phase as a function of a real field has shape
arctan(tanh(x) tan(θ)), analogous to the hyperbolic tangent in
Ding–Song–Sun, but here both effective offsets and effective angles
change between the two measures. I could not justify the scalar
interpolation step with these changes. Another approach expands
|Z(h+iY)|² in FK components of the disagreeing sites, with positive
factors cosh(2 sum h)−1 on the marked components. Exterior signs are
uncontrolled. An unoccupied edge of a marked FK component imposes
a ferromagnetic rung between the copies at the exterior neighbour,
leaving a bilayer at pure imaginary field with boundary rungs. It
is unsafe to assume uniform positivity for all such bilayers.
