# Two remote marks in a contact derivative, 22:28–32 UTC

Aim to prove universality of local quartic response g(r) via estimating A_K=G−G_{D-K} as a sum over p∈K of local charges. K is an enriched bridge, its Palm near p has two rooted arms. Interpolate reducing couplings of all bonds incident to K (or deleting a randomly ordered subset). G response per contact vertex at p is positive integral of
J_D(p,e;X,Y)=W_D^{pX,eY}(p not connected e)
on the graph D with K partially suppressed, e neighbour. X,Y distant. Divide by full G(p,X)G(e,Y) or weight h=1/χ. g=average integrated charge. Need asymptotic factorization between K near and far with error o(1/B) in expectation, including marks of K at remote locations and of J beyond a power gap. A route to lower estimates follows.

Conditional law W_D^{pX,eY} on separated components K1,L containing p,e. V_b,V_c marker averages from strongmix over distinct power-separated record bands inside outer shell, b inner radius band L_b, c much smaller L_c. Evaluate under unnormalised disconnection. Pointwise 3xy−x²y−xy²≤1 for nonnegative x,y. Therefore
J≥ 3⟨M_bc⟩−⟨M_bb'c⟩−⟨M_bcc'⟩
with ⟨⟩ averaging normalized markers and M summed disconnection restricted to visits b∈K1 and c∈L, etc. Triple markers easily upper by conditional two-visit chain: condition on L, use chains b→b', then c on L off K1, dropping continuation G costs. Net leading coefficient density in two normalized marker times s,t∈[0,1] is −1+2s+2t (integral 1, negative part mass 1/24, manageable via bootstrapped loss or telescoping). 
M_bc = Σ_L W_D^{ec,cY}(L) G_{D-L}(p,b)G_{D-L}(b,X). First factor of approximation
G_D(b,X) Σ_{K1} W_D^{pb}(K1) G_{D-K1}(e,c)G_{D-K1}(c,Y)
(direct switch and conditioning).
Two losses relative to desired leading J_D(p,e;b,c):
Δ = Σ_L W_D^{ec,cY}(L) G_{D-L}(p,b) A_L^D(b,X),
Δ'=G_D(b,X) Σ_{K1}W_D^{pb}(K1)G_{D-K1}(e,c)A_{K1}^D(c,Y).
For the first, upper bound G_{D-L}(p,b) by a bounded function f(L_loc) of L inside Λ_a, a≪c≪b. Use G_{D−(L_local∩Λ_{a0})} with a0≪a to avoid any returns issue for upper. Disjoint exchange gives exactly
Σ_U W_D^{bX}(U) (W_D^{ec,cY}(f)−W_{D-U}^{ec,cY}(f)).
U misses Λ_{c^{1+η}} up to power errors. With f on both currents restricted inside Λ_a, cY in either expectation can be replaced by an independent sourceless current times G_D(c,Y), resp G_{D-U}(c,Y), via peel and interpolation. The ec short law and sourceless agree on local test up to power errors under D and D−U, since ec avoids distant U with high probability in unnormalized mass. Hence
Δ ≤ W_D^{ec,∅}(f) I_D(b,X;c,Y) + power ≤ W_D^{ec,∅}(f) I_F(b,X;c,Y)+power
by CJN, and I_F small by new inverse Gamma plus hit estimates: normalized cost ≤Cδ for narrow power gap δ, ≪1. Δ' similarly by replacing G_{D−K1}(e,c) with local f(K1) from Λ_a. U law W_D^{cY} misses Λ_a. Here K1=pb with b≫c. Need W_D^{pb}−W_{D-U}^{pb} on f. If apply switching via ∅ supplement cannot peel pb because rooted near. Instead choose c≫b or insert a *third mark d≪c,b in pb* using inner concentration. Alternative split losses by different orders or use lemma below.

