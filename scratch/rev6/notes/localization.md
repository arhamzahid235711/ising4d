## Observation filtration ideas, 20:40

Use the scalar Ising channel Y_s=sσ+W_s. Posterior interactions are unchanged, fields Y_s; covariance matrix C_s(Y), mean covariance A_s. Ding–Song–Sun and FKG imply 0≤(C_s)_{ij}≤G_{ij}. The innovations martingale and filtering identity give ∂_s A_s=−E C_s² and A_s≤(U+sI)^{-1} in Loewner order. Thus
∂_s A_s^{-1}=I+A_s^{-1} E[(C_s−A_s)^2] A_s^{-1}.
At p=0 and transverse modes use Fourier translation invariance to express the second term by the variance of random susceptibility divided by average squared. A possible route to the direct correlation bound: estimate ∫(ψ_s(0)−ψ_s(p)) ds using spatial second moments of random covariance differences and relative susceptibility variance. The latter should be small via the IR bound and posterior smallness E(m_i²)≤sB. Large-s regime: Ising in strong random fields need uniform exponential decorrelation; large-t unconditional estimates alone insufficient.

For plane observation only, conditional mean f_x of spin given all spins on a plane satisfies E f_x²=G(x,Rx). The nonlinear part after linear regression represents precisely the gap between two-point transfer and that of a Markov Gaussian. One can monitor by gradually revealing plane data. Large-s screening with inequality via conditional Lipschitz requires an upper on half-space 2-point function G_H from bulk to boundary (unproved sharp exponent). 


**Important improvement.** Use Q=adjacency+2d I positive semidefinite and Y_s=sQσ+W_{sQ}. The posterior is ferromagnetic with couplings β−s and fields Y_s. Hence C_s≤G_{β−s} entrywise (DSS) for all fields, uniformly gapped with χ_{β−s}≤B/s at every positive observation time. Then ∂_s A_s^{-1}=Q+A_s^{-1}E[(C_s−A_s) Q (C_s−A_s)] A_s^{-1}. Integrate until s=β when product spins give A_β diagonal. The constant term reproduces the elementary bare kinetic. For spatial second moment coefficient D_s= Σ |z|² A_s(0,z)/a_s², a_s=Σ A_s(0,z), derivative contains <Cov(χ_s,b_s)>/a_s² where χ_s,b_s are random susceptibility and second moment of conditional covariance rows. If relative fluctuations cost a power of (1/D)² from the tree bound, D_0 bounded by poly(B) times a small power of log.


### Real-field cluster identity

Duplicate σ,τ with same field, t=(σ-τ)/2, s=(σ+τ)/2. On t-connected set K joining x,y in the expansion of 2⟨t_x t_y⟩ let w_h(K)=W_0^{xy,∅}(K)(E_{D,0} e^{hσ}/E_{F,0}e^{hσ})², D=K^c. Then C_h(x,y)=Σ w_h. This follows by expanding pair couplings on the t-cluster, cf. CJN erratum eq.(8), for real fields. Write d_K(z)=m_h(z)-m_{h,D}(z), extending by zero. Differentiate for κ3(x,y,z)=−2Σ w_h(K) d_K(z). Insert σ_zτ_z in the duplicate. On K it equals −1; outside K it has conditional expectation m_{h,D}(z)². The LHS is
2⟨t_x t_y σ_zτ_z⟩=C_xy m_z²+κ3(x,y,z)m_z−C_xz C_yz.
Substitute the preceding identity, obtaining
Σ_{K:z∈K} w_h(K)= C_xz C_yz + Σ_K w_h(K)d_K(z)².
At h=0 this is ordinary switching. Goal upper bound w_h over many z via adaptive noise interpolation. 


Potential key inequality: let F_B(h)=log E_{B,0} e^{hσ}, W_b(K)=W_0^{xy,∅}(K). Then
D_F(x,y)=G_F−C_{F,h}=Σ W_b(K)(1−exp(−2(F_F(h)−F_{K^c}(h)))) ≤2Σ W_b(K)(F_F−F_{K^c}).
Upper ΔF by adding isolated sites, then raising edges touching K. DSS: ∂J F = C_h−G +m_i m_j ≤ (m_i²+m_j²)/2. Thus D≤CΣ W_b(K)Σ_{i∈K^+}∫ m_{i,K,t}(h)^2 dt, with m of predetermined subgraphs. Typical m is subgaussian on scale √(s B). The same gives a lower bound on ΔF by a *quadratic* cost of C_h−G at local bonds, using this D inequality itself with zero-field weights. Thus ΔF in absolute value is bounded by averaged m² over predetermined domains times B |K|, and has moments on scale s·poly(B)·|K|. For a constant vertex cluster K, Fermionic quadratic absorption uniform. Need use to control w_h(K) entropy.


### Major alternate approach: Poisson deletion filtration (20:46)
Let a sourceless DOUBLE current be independent of rate-one clocks at each vertex. D_s = remaining graph after deleting all components hit by time s. Then L_s=E G_{D_s} equals Σ_K W_β^{xy,∅}(K)e^{-s|K|}. Marking one visit on the path gives
−∂_s L_s=E G_{D_s}^2, exactly. Conditional drift of G_D is −G_D². This is a purely graphical way to follow the covariance along a localization: no mixed fields at all! Jumps at z remove the double cluster there. Quadratic variation of fluctuations can be bounded by the zero-field tree diagram: G_D−G_{D\C}≤Σ_{u∈C}G_D(x,u)G_D(u,y) via current conditioning. Two-site membership of the removed cluster summed over z follows from ADC. At β critical need uniform control of G_{D_s} after many deletions. Distinguish typical cumulants from realized holes and prove strong row moment bounds by recursion.


For s∈[0,c0], L_s(x,y)≤G_{β−cs}(x,y). Compare cluster weights for a fixed vertex set K, log derivative bounded above by C |K| (counts conditional on parities and support). With λ=t+s, j=log(1/λ), B=B(β), use sliding and DP Cauchy ξ²≤CL_*²≤C χ_{β−cs}√(Bj)≤CB^{3/2}√j/λ. Axial moment representation gives a uniform envelope H_s(r)≲√(B/j) r^{-2}e^{-cr/R_s} for r≥λ^{-1/4}, R_s²=B^{3/2}√j/λ. For G_{D_s}, any finite product in expectation bounded by products of these envelopes with c divided by number of factors via Hölder and G_D≤G. Let Γ_s be quadratic variation of jumps, using Δ_z G_D≤Σ_{u∈C_z}G_D(x,u)G_D(u,y) (switch with deleted graph + union bound) and P^{∅∅}(z,u,v together)≤2 G_D(z,u)G_D(u,v)G_D(v,z). Thus in row-sum norm EΓ_s≤ CB^C λ^{-3}j^{-2}, since convolution diagram scales χ³ a^4, a=√(B/j).
Set R_s(p)=(1/Ĝ(p)+s)^{-1}. For normalized plane wave u_p, d[(G_{D_s}−R_s)u_p]/R_s(p) = −G_{D_s}[(G_{D_s}−R_s)u_p]/R_s(p) ds + dM_s u_p/R_s(p) (interpret as differential of quotient). PSD left damping and Ito then give, at p=0 for s small, relative variance at most ∫₀ˢ EΓ_r/R_r² dr ≤ CB^C/j(s). Need recover more than 1/j relative variance or avoid integrating a square root for D derivative. Seek scale local concentration or covariance upper directly. 


**Strong fix for damping.** Terminal-time martingale M_r=E[G_{D_s}(x,y)|D_r]=L_{s−r}^{D_r}(x,y). For deleting a vertex w in a domain D, absolute change of L_u^D is bounded by
C Σ_a G_β(w,a)^2 G_{D,β−cu}(x,a)G_{D,β−cu}(a,y).
Lost terms where K hits w directly (ADC visit). Disjoint K weight increases by changing exterior partition factors. Log ratio ≤C Σ_{a∈K} G_β(w,a)^2 by interpolating couplings touching w and using G−G_{K^c}≤Σ G G. Weight ratio uniformly bounded for a single w. Telescope over w in removed cluster. For r≤s/2 both depleted propagators have temperature cutoff β−cs/2, remaining triangle G_r G_r*G_r estimated by Hölder with L_r. For r≥s/2 apply Hölder jointly to all five/ seven legs relying on E G_{D_r}≤G_{β−cr}. Two additional convolutions by G_β² cost ≤B² (unweighted), via radial decreasing envelopes or ℓ^p convolution; moments only on the legs from x to y. For r≤s/2 use G_r envelope at larger R_r, ratio ≤ [(t+s)/(t+r)]^0.6, generating integrable additional factor by small weakening r^{-ε} envelope. Get scale-local relative row variance ≤CB^C j^{-2}. Then derivative of D_s bounded by CB^C j^{-3/2} if a_s≳1/λ. Need lower a_s in worst regime.


### Exact nonlinear clock flow for the fourth interaction
At a deterministic state D denote I(x,y;z,w)=−U₄/2. Then
E W_{D_s}^{xy,zw}(disc) = W_D^{xy,zw}(disc, weight exp[−s|K_x∪K_z|]).
Differentiate at 0, conditioning on K_z for visits to K_x, etc. Obtain −G(z,w)E^{zw,∅} [(G_{D\setminus K_z}²)(x,y)] plus exchanged x,y pair. For I=Gxy Gzw−(disc), using generator L(Gxy Gzw), get
L I= −Σ_{a=1}^4 G·_a I  + G(z,w)E^{zw,∅}[(Δ_K G)^2(x,y)] + G(x,y)E^{xy,∅}[(Δ_K G)^2(z,w)] + Γ_{xy,zw}.
Here Γ is jump covariation of G, sum over z of sourceless cluster deletion. All three remainders are nonnegative. Candidate exact one-loop RG recurrence with coefficient 3 through these three terms. Investigate thermal ratio derivative via close-pair insertion, compare two types, target a/b=1/3. 


### Transport the test functions
Let h'_s=G_{D_s} h_s, h_0≥0. Then m_s=G_{D_s}h_s is a nonnegative martingale. For the interaction I_D[h^4] the four linear terms cancel exactly, so a submartingale with drift 2 H₁+H₀≥0 where H₁=Σ_{zw}h_z h_w G(z,w) E^{zw,∅}||Δ_K G h||₂², H₀=Σ_p E^{∅,∅}(h^T Δ_{C_p}G h)². This avoids covariances between I and G under the random environment. Need control martingale growth via these same H terms. h=1/χ constant initially makes m_0=1. Terminal time s≈1 local. Investigate a bound on H₁ in terms of I_D and self-energy variance via structural comparisons. 


Likewise Q_s(u,v)=Σ h_x h_y W^{ux,vy}(disc) has drift
Σ_y h_y G_{vy} E^{vy,∅} Σ_p G_{K^c}(u,p) Δ_K m(p)  + exchanged u,v,
nonnegative. Q_0(0,e)=q, m_0=1. Want relate logarithmic derivatives dQ/Q vs dI/I, with exact 1/3. 


### Uniform operator moment bounds
Since each deletion makes G smaller entrywise, for every k≥1, L(G^k) ≤ −G^{k+1} entrywise: use G^k−(G−A)^k ≥ A G^{k−1}, then average. For k=1 equality. Iterating gives E G_{D_s}^k ≤ (k−1)! (s−r)^{1−k} L_r entrywise. Also operator bound ‖E G_{D_s}^k‖ ≤ k! s^{−k} up to constants via L_s≤(G^{-1}+s)^{-1} in Loewner order from variance. From local trace powers get ‖G_{D_s}‖ in a box on scale temperature radius ≤ C log(j)/s with probability 1−j^{−M}. A possible way to remove B factors in row moments. 


### Near-terminal gradient strategy for stronger bubble bounds (21:03)
For any f_u=P_u f and d_w^D(u)=f_u(D)-f_u(D-w) (zero if w absent), commute with the generator. With p_D(C)=P_D(C_z=C), any z in C, and Δ_C f(D)=f(D)-f(D\C),
(∂u−ℒ_D) d_w^D(u) = Σ_C (p_{D-w}-p_D)(C) |C| Δ_C f_u(D-w).
For a∈D, Σ_C |p'−p|(C)|C|1_{a∈C}≤2Σ_{C∋w,a}p_D(C)|C|≤4 M_wa M²_wa by p'≥p on C avoiding w and Σ_{C∋a}p'|C|≤Σp|C|. Thus the commutator propagates absolute gradients with a triangle kernel Θ_D(w,a)=M_wa M²_wa. At time r, its local norm is O(a_s² log²j /λ_r) on typical boxes at λ_r∈[λ_s/j^A,λ_s] by the local norm bound on M_r, cutting out |w-a|≤ρ=λ_s^{-1/2} j^{-D}, using B IR bound on M² near, and M²≤Ca_s² log j otherwise. Want Grönwall on length A log j if a_s²=B/j ≪ log^(-C)j. Early bracket at λ_r<λ_s/j^A negligible by old estimates whenever B≤poly(j). Difficulty: commutator involves states with further deterministic holes. Need control norm of terminal M via trace in any such process conditional on base M. Investigate iterating in uniform deterministic-state bounds, avoiding conditioning bad states. 


The full four-flow symmetry gives the **strong sharp order triangle estimate**
Γ_{xy,zw}≤ 2 G(x,z)(M²)(y,w)+2G(y,w)(M²)(x,z)
by permuting, using A_C≤G and Σ q_C A_C=M². In particular Γ_{e_a,e_b} bounded by triangle for adjacent oriented bonds. Useful local energy concentration.

Markov-chain curvature: define q_C=|C|p_D(C), J_{CE}=q_C q_{D-C}(E) symmetric, d_C=f(D-C)-f(D). Then
ℒ Γ−2Γ(f,ℒ f)=Σ_{CE disj} J_{CE}(d_{CE})²+Σ_{CE}(q_C q_E−J_{CE})(2d_C d_E−d_E²).
Off-diagonal via Schur with h_C=|C| has norm ≤2 max_w E_D |C_w|² ≤4 max (M³)_ww because p increases for disjoint C and Σ|C|² p_D(C) decreases upon deletion. (M³)_ww ≤ C a_s² log j ‖M‖ + poly(j)ρ² on a local box, cutting BOTH close distances first then applying spectral norm. But Σ_C(q_C q_E−J_{CE})=|E|q_E gives a potentially large unfavourable term when the cluster is long. For fixed C the commutator can instead be written (∂u−ℒ_{D-C}) d_C f=Σ_E(q_{D-C}−q_D)(E) d_E f(D), with all gradients on SAME full domain. Propagation here artificially keeps C in the graph and can cost exp(u|C|).
An alternative: two conditional copies after r=s/j^A. Their difference D=X−Y satisfies dD=−(XD+DY)dt+dN; PSD on both sides damps Frobenius squared. Direct EΓ_F=Σ_{x,y}Γ_{xy,xy}/volume ≤2Σ M_ab (M²_ab)^3 ≤C a_s^6 log^C(j)/s. Thus E||D_s||_F²/V ≤ C a_s^6 log^C j up to early bracket. To infer row concentration need radius control at natural s^{-1/2} scale (volume losses of j^C currently).


**Mixed marginal generator**: put L^{ij} f=−(1/2)∂_{Jij} f+Σ_K W_D^{ij}(K)(f(D\K)−f(D)). Then L^{ij} G(x,y)=−(G(x,i)G(j,y)+G(x,j)G(i,y))/2. For i=j reduces to pure clocks. For adjacent edges this runs a real temperature decrease + source-loop deletions. All these generators should commute via differentiating W. Investigate covariance and submartingale consequences, interpolation between thermal and clock directions.


Mixed generator confirmed by marking both currents' edge units at rate 1/(2J), entire component containing marked edge is then deleted, unmarked couplings decrease by 1/2. Spatial generators commute. Key idea for wave: take clocks on separating hyperplane and run to absorption, L_∞ across plane vanishes. Compare to deterministic Schur complement after linear regression, with discrepancy given by integral of conditional covariance of plane rows. Boundary has dimension 3, so |x|^{-2} gives power integrability on one side and summable square on the other, no radius cutoff required if work at natural plane depth! Could prove uniform axial spectral lower by bounding discrepancy across dyadic scales. 


For plane deletion M_s=G_{D_s,HH}, b_s=G_{D_s,Hx}. k=M_0^{-1} b_0. Residual wave S_0(x,Rx)=G(x,Rx)−b^T k is ∫₀^∞ E⟨Y_s(x),Y_s(Rx)⟩ ds with Y_s=b_s−M_s k, Y_0=0 and dY=−M_s Y ds+noise. Early interval s≤K/(aR) contributions via direct triangle diagrams O(K² a⁵/R²) for smooth external test plus IR and local cutoffs. For s large need upper L_s(x,Rx) vs a/R², from small plane visit counts. Alternatively adapt k_s=M_s^{-1} b_s at all times, exact loss of projection under each jump gives S_0 as integral Σ_C q_C ⟨η_C^+,M_{D-C}^{−1}η_C^-⟩ with η_C=b_{D-C}-M_{D-C} k_s. Need small inverse energy of smooth η. 

