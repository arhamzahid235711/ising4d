# Identifying the mass and quartic flow coefficients

At h=1/χ and transitive initial graph m=Gh=1 put μ_K=Σ_{xy}h_x h_y W^{xy}(K), d_K=A_K h, g=I[h^4]/V, p_z(C)=P(C_z=C). Identities
Σ μ_K 1(a∈K)=1,  Σ μ_K d_K(a)=g χ,   H1/V=Σ μ_K d_K(a)^2. Jensen alone gives ≥g² χ³/V only. Need spatial localization to infer a useful lower bound.
More generally
Σ μ_K 1(a,b∈K)=2 m_a m_b G(a,b) − Σ_C p_b(C)d_C(a)^2
by switching at a, conditioning on C_b in two px,py currents off a. The second term is not merely the product term, it captures connected corrections.
Σ_C |C|p_D(C) 1(a,b∈C)=2G(a,b)G²(a,b)−Σ_z E_{C_z} A_C(a,b)^2 (check indices, by applying same identity h=δ_z). Hence H0,V-normalised and H1 should both be asymptotic to 2 g² (G³)_{00} if, on macroscopic current clusters K, d_K≈g G 1_K and h^T A_C h≈g |C| in L². Aim for a scale separation argument by expanding A_K as response to independent cluster hit using exact cluster weights.


**Key exact bound (21:19)** for a sourceless double-current component C_w, any p,v,y:
E 1(p∈C_w) A_C(v,y)
 = G(w,p)² G(v,y)−Σ_K W^{vy}(K)G_{D\K}(w,p)²
 = Σ_K W^{vy}(K)(G(w,p)+G_{D\K}(w,p)) A_K(w,p) ≤2 G(w,p) I(v,y,w,p).
Expose both components to swap the roles of C and K, true also at coincidences. Thus the deficit in every two-visit bound is at most 2 Σ_p G(a,p)G(p,v)G(w,p) I(v,y,w,p) via A_C(a,v)≤Σ_{p∈C}G(a,p)G(p,v). This gains a power by improved tree when all sites well separated, incl. h=1/χ. Key for mixing through third power and direct variance estimates on clocks! 


### Soft killing on a typical cluster, toward sharp improvement of ADC (21:27)
For deterministic K and clocks supported on K, X_s=G_{D_s}h on K obeys drift −M_s X_s with M_s=G_{D_s}[K,K]. For h≥0, by GKS,
h^T A_K h ≤ ∫₀^s E∥X_r∥² dr + E∥X_s∥², h^T (G−L_s) h =∑_{U} W^{hh}(U)(1−e^{-s |K∩U|}).
Indeed G_{D-K}≥G_{D_s-K}, A_K^{D_s} bounded by visits. Resolvent lower in Loewner. For typical random K with law μ the local row M_0 1 at uniform p∈K averages 2B by two-visit formula and improved deficit. Need concentration of M_0 on constant and control of direct Γ_s on K. Want X_s≈1/(1+2sB) for s up to order B^{-1/2} or 1, to infer sharp capacity upper and expected |K∩U| Palm reciprocal. The true capacity g≈1/(3B), so entropy correction likely large.


Important lower tail without three visits: for g_z=G(p,z)1_D and V=Σ_{z∈K}g_z, E_{p*,p*} e^{-s V}=E m_s(p)^2 where m_s=G_{D_s}h and rates g_z. For a single enriched arm E_{p*,∅} e^{-sV}=E m_s(p). Because 0≤m_s≤1, Palm lower tail follows from single enriched occupancy by Laplace. In fact for all decreasing tests via coupling of full root cluster? For a fixed sourceless second current replacing by source p* adds monotonicity for avoiding any fixed set, not full stochastic domination. Laplace enough via Chebyshev+weights. Need P(V<cB)≤C/B for hit upper (can lose small factor via c=ε).

