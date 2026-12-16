## Central 4-source block question

In a connected component of a double current with sources xy,ab all bridges carry odd boundary, so after contracting bridgeless blocks the four leaves issue from one central block. Select the last unit bridge from x to this block. Remove that edge f=(u,v), condition on the whole x component, and denote its complement by D. In D the remaining four terminals v,y,a,b have no bridge separating v from all three of y,a,b. If the mass with this condition admits an upper bound by G_D(v,y)G_D(v,a)G_D(v,b), the AG inequality follows after multiplying the G_D(v,y) by the first component mass (recovers a genuine pivotal derivative); moreover, the other two factors see depletion by the whole xu component. This should yield an improved upper susceptibility bound using the avoidance theorem.

Fixed total of three labelled colours. Two colours join in a subset H of edges of G. Their number of labellings with first boundary ∂H, second boundary empty is 2^{r(H)}, r(H)=|H|-|V|+k(H). Third colour is the complement. Test inequality:
L=Σ_{∂H=vyab, λ_H(v;{y,a,b})≥3 with all terminals connected and v able to send one unit to each terminal} 2^r(H).
R=Σ_{∂H=va△vy, v↔a and v↔y in H} 2^r(H)  (complement has boundary vb).
Any of the three outer terminals may be chosen as the third colour.
Two-terminal special case a=b=y=t: L = Σ_{∂H=vt, λ_H≥3}2^r(H), R = Σ_{∂H=0, v↔t}2^r(H).
A stronger conjecture is obtained by fixing an arbitrary Eulerian subgraph A (one of the two colours) and comparing unweighted counts on E minus A with A added deterministically for the λ-and-connectivity tests. No inference until proved. Beware adaptive switchings which change the first path under recolouring.


### Binary matroid formulation

For two-terminal graph G with ∂G=st, let V=F2^r index the cycle space in some basis, r=dim cycle. Each edge is a column m∈M⊂V. A linear form b on V gives an even edge subset A_b={m:b(m)=1}. Put B_b=M\A_b. Multiple equal columns can be treated as one, a zero column prevents any bridgeless case. Cycle rank of the complement of a set A is r−rank(A). A_b's complement has no bridge iff A_b is a flat, i.e. span(A_b)∩M=A_b. A_b connects s and t iff the complement B_b sits inside an even subset iff there is a functional 1 on B_b ("affine"). Keeping the factor 2^r out, the conjecture becomes

Σ_{b:A_b flat} 2^{-rank A_b} ≤ Σ_{h:B_h affine} 2^{-rank B_h}.

This can be investigated for general binary matroids, though cographicity is given. Equivalently for 2r-dimensional ordered pairs of functionals, count (b,d) with A_b, A_d disjoint and A_b flat versus (h,g) with A_h∪A_g=M. No bridge in complement means for every column off A_b there exists a choice of d with A_d disjoint from A_b and containing that column.

### Opposite three-colour inequality, for response to a deleted set

We want for a fixed vertex deletion D^c
G_D(v,b)/G_F(v,b) ≤ P_F^{vb,∅}(v connected b off D^c).
Condition both currents outside D. Sufficient is for arbitrary source sets X=vb,Y,Z inside D,
W_D^{X△Y,Z}(v connected b) ≥ ⟨σ_X⟩_D ⟨σ_Y⟩_D ⟨σ_Z⟩_D.
This is equivalent to P_D^{A,Z}(v connected b) ≥ P_D^{A,∅}(v connected b) with A=X△Y. The LHS is symmetric in X,Y,Z by switching, as W_D^{X△Y△Z,∅}(\mathcal F_X ∩ \mathcal F_Y) where \mathcal F_X means the graph contains a subgraph of boundary X. Try general X. For fixed labelled total F, multiply unnormalised by one extra sourceless partition function. Compare:
Σ_{U even subset} 2^{r(F\U)} 1[F\U admits X,Y] ≥ number assignments of edge colours 1,2,3 with respective boundaries X,Y,Z (∂F=X△Y△Z).
After identifying the three colours with the nonzero elements of F2², the right counts nowhere-zero flows with boundary (X△Z,Y△Z). Left indicator equivalent to feasibility of that boundary off U. A natural linear-code extension to arbitrary binary matroids fails for 7,4 dual Fano (ternarycheck.py). Tested all X,Y in 50k random small graphs with no failure (allcolours.cpp 0 50000 8 10). PSD of the kernel M_{Y,Z}=W^{X△Y,Z}(F_X)−⟨σ_X⟩⟨σ_Y⟩⟨σ_Z⟩ fails already on 4 vertices (reflection.py).

