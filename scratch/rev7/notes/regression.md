## Amputated four-point function, 20:01 UTC

For arbitrary finite zero-field Ising with nonnegative couplings, put U=G^{-1} and R_i=Σ_j U_{ij} σ_j, so ⟨R_i σ_j⟩=δ_{ij}. Define
D_i(a,b,c)=-1/2 Σ_j U_ij κ_4(j,a,b,c).
Numerical conjectures: 0≤D_i(a,b,c)≤G_{ia}G_{ib}G_{ic}, -U_ij≥0 for i≠j, and -U_ij≤C G_ij³ for non-neighbours under local coupling boundedness. Latter would give genuine power log via χ2/χ²≤C+C Σ |x|² G(x)^3. D positivity could give an M-matrix property via adding a weak triple-star. Expanding conditional spins via tanh on nearest neighbours reduces to a variant of upper D bound for higher odd sets.

Cavity relation: condition σ_i=+1, remaining spins have nonnegative fields h=J_{i:}. Set m_j=G_{ij}, C=covariance in this model, and b=C^{-1}m. Then U_{ii}=1+⟨m,b⟩, U_{ij}=-b_j. For any odd A off i, ⟨R_i σ_A⟩=(1−m·∂_m)⟨σ_A⟩_h where ∂_m uses h=h(m). Need 0≤(m·∂_m−1)⟨σ_aσ_bσ_c⟩_h≤2m_a m_b m_c. For coincident a=i other two b,c, 2D_i=−m·∂_m ⟨σ_bσ_c⟩_h (check sign). Likely sign reversed: ⟨R_iσ_iσ_bσ_c⟩=⟨σ_bσ_c⟩−m·∂_m⟨σ_bσ_c⟩, so 2D_i=+m·∂_m ⟨σ_bσ_c⟩_h. GHS and b≥0 would give both bounds for this. Explore preserved inequalities via coupling derivatives at fixed magnetisation.

Correction above: the sign is positive in 2D_i(i,b,c)=m·∂_m ⟨σ_bσ_c⟩, hence GKS/GHS plus b≥0 would handle this.

### Derivative identities for a proof by a cone

Let P_A=U ⟨σ σ_A⟩, f_A=σ_A−P_A·σ, K(A,B)=⟨f_A f_B⟩. A and B are triples. For singleton sets the residual is 0. P_{A,j}=Σ_{a∈A}δ_{ja}G_{A−a}−2D_j(A). The following exact identities differentiate at zero fields varying one edge λ_{ik}.
* ∂P_{A,i} = ⟨R_i f_A σ_iσ_k⟩=Σ_{j≠i} U_{ij}K(A,ijk). Thus positivity of all triple K and −U offdiag imply ∂D_i(A)≥0 for i not in A, deforming only the edges incident i (start i isolated).
* ∂U_{ij}/∂λ_{jk}=−δ_{ik}+2Σ_{l≠j}U_{jl}D_i(l,j,k), i≠j. Thus D≥0 and M-matrix signs give monotone −U along all edges incident either i or j.
* ∂K(A,B)/∂λ_e = K(A,B△e)−Σ_j P_{B,j} K(A,j△e)−G(e)K(A,B) when e touches B. Negative terms at j∈B are obstacle. For e both ends in B, derivative nonnegative when K(A,B)=0 under sign conjectures.
* Orthogonality Schur complement: odd Walsh Gram M_{A,B}=⟨σ_{A△B}⟩ equals exp(Σ J_e S_e) /Z on odd subsets, S_e toggles pair. K=(P_{≥3} M^{-1} P_{≥3})^{-1} on the corresponding subspace. Want K(A,B)≥0 at least for triples and an upper by sum of products of three G across matchings. Star tree examples saturate signs. A direct activation at a new neighbor/endpoint and first-violation argument might work if the negative terms in K' can be absorbed. K(A,B) has zero entries for triples separated by separator of size ≤2 (conditional expectation onto two boundary spins is linear). Possible relationship to disjoint paths.
* For exchangeable n independent replicas conditioned Σ σ_i^{rep}=0 at every site, the covariance of centered, sqrt(n)-rescaled empirical sums of odd products tends as n→∞ along even n to K(A,B), by conditional CLT. Could use GKS on balanced slice spins but Fourier of single-site balanced slice has sign obstruction (four distinct modes).
Numerical checks checks/test_K.py, deriv_test.py and regression.py. 36,000 small random n=8 cases consistent with D bounds. Further explore high-order signs and sharp product bounds. 


### Isolated pivotal conjecture for the inverse route

K(A,B) for triples observed to satisfy 0≤K(A,B)≤permanent(G_{A,B}) in 14,400 small graph tests (K_perm.py). On-triple coefficients p_i(A) actually CAN be negative (e.g. highly saturated star with i central and A includes i). If the K sandwich holds, the incident coupling identities give M-matrix signs via joint integral Gronwall over all smaller couplings. For non-neighbours i,j, vary i's edges from zero. Bound −U_ij via Σ_w −U_iw D_j(i,a,w), w=j contributes bounded multiple of −U_ij via coincident bound or crude constants. For w≠j and D_j(i,a,w), vary j's edges from zero, integrate Σ_z −U_jz K(iaw,jbz) using permutation bound. Since Σ_{z≠j}−U_jz G_ℓz=U_jj G_ℓj for ℓ≠j, all terms ≤C G_ij G_aj G_wj by comparison of neighbours in the full graph and GKS when re-enlarging parameters. Then sum in w similarly. Gives −U_ij≤C G_ij³. No higher-order P_A needed. Focus on K.


### A parabolic identity to explore

Fixed-mean parametrisation of the HS (Polchinski) flow varying interactions with Q=J+diag large PSD. For m=∂_h log Z let C=C(t,m) be covariance at the corresponding fields. F(t,m)=E f(σ) for arbitrary f satisfies D F=0, D=∂_t−(1/2)(C Q C):∂²_m. D C=C Q C. The projected covariance Φ_{fg}=Cov(f,g)−(∂_m F)^T C ∂_m G satisfies
D Φ_{fg}=Σ_{i,j}(CQC)_{ij}(∂_i∇F)^T C (∂_j∇G).
Derive carefully, the ∂_i C terms should cancel by symmetry of three-score tensors via C. Gives a route to Gram bounds via fixed-mean Hessians, conditional Taylor expansions, maximum principles. For each diagonal Q=e_ie_i^T (Ising means no interaction change), (C_i·∂_m)^2F with C held fixed vanishes because varying one h_i is an affine mixture of ± spin conditionals. Φ_{fg} concave on these lines for f=g. Need exploit replica reflection or GKS if f,g triples.

### Duplicate sectors after pinning a common spin

K(gab,gcd) equals residual covariance of two pairs in ferromagnet with h=J_{g:}≥0 (condition σ_g=+). Duplicate (σ,τ), D={σ≠τ}, t=(σ−τ)/2, s=(σ+τ)/2. Conditional on D, t and s are independent Ising on D,S with parameters doubled, h=0 on D, h=2h on S. Weight ν(D)∝Z_D Z_S log-supermodular. The pair difference/2 equals t_a s_b+t_b s_a. Conditional linear regression vector r_A(D)=e_a m_S(b)+e_b m_S(a) with m_S=0 off S, decreasing coordinatewise in D. Conditional residual covariance is nonnegative by GKS. The remaining term is a matrix weighted covariance E[r_A^T M_D r_B]−E[r_A^T M_D] E[M_D]^{-1} E[M_D r_B] where M_D=G_D for doubled parameters extended zero outside. Seek FKG-like positivity at least for r_A,r_B. For triple in positive field the corresponding regression vector is more subtle, due to all-three-in-D event. For disjoint A,B maybe condition on g∈A and use induction on D.

Recursive FKG-like route: expose D one site at a time. At each split, weighted residual covariance separates into conditional residuals plus (r0−r1)^T[(pM0)^{-1}+((1−p)M1)^{-1}]^{-1}(s0−s1), parallel sum on common range. If the conditional regression vectors are ordered on every common active coordinate, and the mean covariance matrices have M-matrix inverses, this term is nonnegative. Need explore whether such order holds via pinning comparisons. On full sector leaves it holds for pair differences. Intermediate conditioning on {σ_i=τ_i} or σ_i=−τ_i translates into coupling/sign constraints across replicas.
