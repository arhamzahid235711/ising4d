## Depleted AG inequality, 19:39 UTC

Adapt the 3-replica construction of Crawford–Ioffe §4, 0812.4834. Given currents n1:xa, n2:yb, n3:∅, set C=cluster of y in n2+n3. If x∈C, contribution G(x,a)G(y,x)G(x,b). If x and a are connected in n1 outside C, switch xa in n1,n3 outside C, costing W^{xa,yb}_disj by preserving cluster C. Otherwise n1 has an occupied edge f=(u,v) from x-component of n1 off C into C. Count all such units, remove unit, switch x,u in n1+n3 outside C. C is unchanged so switch invertible, n1:va,n2:yb,n3:xu. v belongs to C and x does not. Condition on x-component K in n2+n3; cost G(v,a) E^{xu,∅}[G_{K^c}(y,b)·1(v connected y in yb,∅ on K^c)]G(x,u) = G(v,a) E^{xu,∅}[G_{K^c}(y,v)G_{K^c}(v,b)]G(x,u).
Thus with I(a,b)=1-q(a,b), a=0,b=e,
I(a,b) ≤ B_shift/χ + β Σ_{f=(u,v)}G(v,a) E^{u*,∅}[L_K(v) G_{K^c}(v,b)], L_K(v)=χ_{K^c}(v)/χ, E L_K(v)=q(u,v).
This keeps a full depletion factor beyond the classical AG upper. Aim for gain o(B q) by proving T_K(v,b)=G_{K^c}(v,b)/G(v,b) small under L-biased K. Second application with independent b and y, possibility of higher (star) avoidance. No use of three-colour conjecture required.

### Second derivative of the pivotal mass

Write W=W^{au,cv}[a not connected c], giving one orientation of ∂_{uv} G(a,c). Let K1,K2 be its entire rooted components under the unnormalised W. Differentiating in f, remove one occupied unit. If removal disconnects f's endpoints, the remaining configuration has three components, the joint pivotal mass. Otherwise switch f between colours. For one colour the total reducible mass is
E_W [G_{K1^c}(f)+G_{K2^c}(f)−G_{(K1∪K2)^c}(f)]:
condition on either component and switch on the other. When outside both subtract the common term. Normalisation contributes −2G(f) W. The residual can have positive sign (parallel paths), but is bounded by
2 E_W min{G−G_{K1^c},G−G_{K2^c}} up to replacing both differences by deletions in the depleted graph. Desired much sharper product via GKS / tanh concavity. Since G(f) is local and f far from uv this requires two long arms near f; power saving vs the main double pivot should be possible. Seek single deletion gradient bound via this identity.


### Triple-switched residual representation (21:34)
For pairs A,B,C=(c,d) define T_C=G(C)J(A,B)−Σ W^A(K) G_{off K}(B)G_{off K}(C)−Σ W^B G_{off B}(A)G_{off B}(C)+∑ W^A J_{off A}(B,C). This is the expected signed cross-difference G-G_{D-A}-G_{D-B}+G_{D-A-B} under two disjoint sum-components A,B. Under currents n1:∅,n2:A△B,n3:C, on event disjoint A,B in n12, let X,Y be connections c↔d using n13 off K_A, off K_B respectively, and Z off both. Then these masses are total, X, Y, Z by switching C between 1 and 3 off the prescribed n12 clusters (switchability preserved and image n1:C in the complement). Thus T_C=P(no X,no Y)−P(X,Y,not Z) in unnormalised weights. Parallel alternative paths are the only obstruction to positivity. Floating tests checks/mixedenergy.cpp found no negative cross in 30k 7-site trials, distinct terminals; need adversarial search.

