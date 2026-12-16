\# Autonomous Mathematical Physics Research Project: Exact Logarithmic Critical Behaviour of the Four-Dimensional Ising Model\
\
\## 1. Mission\
\
Conduct an exceptionally deep, original mathematical research investigation into the four-dimensional nearest-neighbour ferromagnetic Ising model.\
\
Your objective is to make a genuine breakthrough at the frontier of rigorous mathematical physics. You are not being asked to write a literature review, reproduce standard perturbative calculations, or provide a speculative proof sketch. You are being asked to discover and rigorously prove new mathematics.\
\
Use the available Persistent-mode computational budget for sustained research, exploration, mathematical experimentation, proof construction, and adversarial verification.\
\
Prioritise mathematical correctness above all other considerations.\
\
\## 2. Primary conjecture\
\
Consider the zero-field nearest-neighbour ferromagnetic Ising model on Z⁴, with spins σₓ ∈ {−1,+1}, unit coupling, and inverse temperature β.\
\
Let βc be the critical inverse temperature, and define the infinite-volume susceptibility by\
\
χ(β) = Σₓ ⟨σ₀σₓ⟩β.\
\
Set t = βc − β > 0.\
\
Prove that there exists a finite, strictly positive constant A such that\
\
χ(βc − t) = A t⁻¹ [log(1/t)]^(1/3) (1 + o(1))\
\
as t tends to zero from above.\
\
The theorem must apply to the original nearest-neighbour Ising model on Z⁴, not merely a weakly coupled continuous-spin φ⁴ model, a hierarchical approximation, a spread-out model, or a perturbative expansion.\
\
\## 3. Hierarchy of research objectives\
\
Your primary objective is the complete theorem above.\
\
If the full asymptotic cannot yet be proved, pursue the following progressively weaker but mathematically significant objectives:\
\
\- Establish two-sided bounds with the exact logarithmic exponent 1/3, up to finite positive multiplicative constants.\
\- Prove that log(tχ(βc − t))/log log(1/t) tends to 1/3.\
\- Obtain a genuinely novel one-sided logarithmic bound that improves upon the strongest existing result.\
\- Establish a new quantitative theorem connecting strong microscopic coupling to a rigorously controlled weak-coupling renormalisation group regime.\
\- Discover and prove an original multiscale random-current estimate that removes a recognised obstruction to the primary conjecture.\
\
Do not replace the primary objective prematurely. Investigate it seriously before moving to weaker targets.\
\
\## 4. Establish the precise state of mathematical knowledge\
\
Search the current research literature, including recent preprints, to verify the conjecture's status. If a complete solution already exists, identify it and investigate a genuinely unresolved stronger version instead.\
\
Study the following papers in substantial mathematical depth:\
\
1\. Michael Aizenman and Hugo Duminil-Copin, “Marginal triviality of the scaling limits of critical 4D Ising and φ⁴ models.”\
https\://arxiv.org/abs/1912.07973\
\
2\. Roland Bauerschmidt, David C. Brydges and Gordon Slade, “Scaling limits and critical behaviour of the 4-dimensional n-component |φ|⁴ spin model.”\
https\://arxiv.org/abs/1403.7424\
\
3\. Hugo Duminil-Copin and Romain Panis, “New lower bounds for the (near) critical Ising and φ⁴ models’ two-point functions.”\
https\://arxiv.org/abs/2404.05700\
\
4\. Romain Panis, “Mass scaling of the near-critical Ising model in dimensions d ≥ 4.”\
https\://arxiv.org/abs/2608.24868\
\
5\. Michael Aizenman and Ross Graham, “On the renormalized coupling constant and the susceptibility in φ⁴ field theory and the Ising model in four dimensions.”\
https\://doi.org/10.1016/0550-3213(83)90053-6\
\
Retrieve additional relevant references, especially papers on rigorous finite-range renormalisation, polymer expansions, random-current switching, critical two-point estimates, bubble diagrams, and nonperturbative universality.\
\
Inspect relevant parts of https\://github.com/openai/math for potentially useful new mathematical methods. Treat all unverified research manuscripts as provisional. Do not rely on an unverified theorem as an established fact.\
\
Maintain a precise register of known results, their hypotheses, their conclusions, and how they relate to the proposed proof.\
\
Never invent a citation, theorem number, author, or previously established estimate.\
\
\## 5. Research strategy A: Nonperturbative entry into rigorous RG\
\
Investigate whether the quantitative marginal triviality estimates for the nearest-neighbour Ising model can be strengthened sufficiently to establish entry into an appropriate rigorous renormalisation group neighbourhood of the Gaussian fixed point.\
\
This is a possible central obstruction, not an assumption.\
\
Construct a mathematically precise coarse-graining framework for the original Ising measure.\
\
Determine whether the blocked field admits a description satisfying the functional, analytic, locality, stability, and remainder bounds required by an existing rigorous renormalisation group theorem.\
\
Investigate control of:\
\
\- Connected correlation functions and cumulants.\
\- Effective marginal quartic interactions.\
\- Higher-order interactions and irrelevant operators.\
\- Derivative and field-strength corrections.\
\- Large-field contributions.\
\- Locality or sufficiently fast decay of effective interactions.\
\- Polymer activities and regulator norms, where applicable.\
\- The critical surface and its dependence on microscopic temperature.\
\- Uniformity of all estimates as t tends to zero.\
\
Do not assume that convergence of finitely many correlation functions to Gaussian moments implies smallness in the stronger norms needed for rigorous renormalisation.\
\
Explicitly identify the additional estimates required to justify that implication, and attempt to prove them.\
\
If an existing renormalisation group formalism is unsuitable for discrete spins, develop a new representation or comparison argument rather than silently applying it outside its domain.\
\
\## 6. Research strategy B: Direct random-current analysis\
\
Independently investigate whether the logarithmic susceptibility exponent can be derived directly from random-current representations, without establishing a complete strong-to-weak coupling renormalisation group theorem.\
\
Study switching identities, backbone representations, intersections of independent currents, truncated four-point functions, bubble diagrams, differential identities for susceptibility, and multiscale separation estimates.\
\
Define F(t) = 1/χ(βc − t).\
\
One sufficient route to the primary conjecture would be to establish, for some c > 0,\
\
F′(t) = c [log(1/t)]^(−1/3) (1 + o(1)).\
\
Together with F(0+) = 0, this would yield the desired susceptibility asymptotic by integration.\
\
This derivative asymptotic is itself a difficult unproved target. Do not assume it or treat it as equivalent without justifying the required regularity.\
\
Investigate whether exact differential identities can relate F′(t) to quantitatively controlled random-current intersection probabilities.\
\
Seek sharp asymptotic coefficients rather than estimates with unspecified constants when those coefficients determine the logarithmic exponent.\
\
Pay particular attention to distinguishing one-sided bounds from asymptotic equalities.\
\
\## 7. Research strategy C: Derive and control the marginal and thermal flows\
\
Investigate whether a rigorous effective description can establish recurrences of the schematic form\
\
g\_(j+1) = g_j − b g_j² + O(g_j³),\
\
and\
\
u\_(j+1) = L² u_j [1 − a g_j + O(g_j²)],\
\
where g_j is a suitably normalised marginal coupling, u_j is a thermal scaling coordinate, L > 1 is the block scale, and a/b = 1/3.\
\
These recurrences are research targets, not available hypotheses.\
\
Derive all coefficients from the actual model or a rigorously justified effective representation. Establish the correct sign, normalisation, remainder estimates, and range of validity.\
\
Investigate whether the marginal recurrence yields\
\
g_j = 1/(bj) + O(log(j)/j²),\
\
and therefore a controlled thermal renormalisation product proportional to j^(−1/3).\
\
Establish the connection between the resulting mass scale and the original susceptibility.\
\
In particular, rigorously justify:\
\
\- Entry into and persistence within the controlled regime.\
\- Uniformity of estimates before the mass scale.\
\- Identification of the physical critical point.\
\- The relationship between microscopic temperature and the thermal scaling coordinate.\
\- Control of temperature derivatives.\
\- The contribution of scales near and beyond the mass scale.\
\- Matching between the effective field and the original spin observable.\
\- Existence of a strictly positive finite asymptotic amplitude.\
\
Bounded multiplicative errors may establish the logarithmic exponent or two-sided estimates, but do not automatically establish the full asymptotic with a convergent amplitude.\
\
\## 8. Independent alternative methods\
\
Do not restrict the investigation to the approaches proposed above.\
\
Explore alternative techniques wherever mathematically justified, including:\
\
\- Exact graphical representations.\
\- Interpolation between discrete-spin and continuous-spin models.\
\- Hubbard–Stratonovich transformations with rigorously verified covariance properties.\
\- Differential inequalities.\
\- Nonperturbative correlation inequalities.\
\- Multiscale probabilistic decompositions.\
\- Rigorous comparison between models in the same predicted universality class.\
\- New combinations of techniques from probability, harmonic analysis and constructive field theory.\
\
Treat every proposed route as falsifiable.\
\
If an approach fails, identify the exact mathematical obstruction. Determine whether that obstruction can be removed through a new lemma or a modified construction. Otherwise, pursue another approach.\
\
Use computer algebra, symbolic calculations, and finite-volume experiments where they can help test conjectured identities, signs, normalisations, or counterexamples.\
\
Numerical evidence is never a substitute for a proof.\
\
\## 9. Sustained research protocol\
\
Maintain organised research files throughout the investigation.\
\
Create:\
\
\- \`literature.md\`: verified references and relevant theorem statements.\
\- \`problem.tex\`: the exact mathematical problem and hierarchy of objectives.\
\- \`known_results.tex\`: rigorously established ingredients.\
\- \`lemmas.tex\`: proposed lemmas, proofs, and unresolved hypotheses.\
\- \`research_log.md\`: concise records of attempted approaches, mathematical findings, counterexamples, and identified obstructions.\
\- \`dependency_graph.md\`: logical dependencies between claims.\
\- \`manuscript.tex\`: the final mathematical research manuscript.\
\- \`referee_report.md\`: an adversarial assessment of the final manuscript.\
\
Allocate the available research budget adaptively.\
\
Spend substantial effort on discovering original arguments, rather than repeatedly polishing exposition.\
\
When encountering a difficult lemma, investigate alternative representations, weaker sufficient statements, limiting cases, counterexamples, and connections with other known results.\
\
Do not stop merely because a standard approach fails.\
\
Equally, do not continue a mathematically invalid approach merely because considerable effort has already been invested in it.\
\
\## 10. Adversarial verification\
\
Before declaring any breakthrough, reconstruct the proposed proof from its theorem statements and independently challenge every essential inference.\
\
Attempt as hard as possible to find a counterexample, hidden assumption, circular dependency, invalid limiting argument, nonuniform estimate, sign error, or unjustified appeal to universality.\
\
Specifically examine:\
\
\- Whether the result concerns the actual nearest-neighbour Ising model.\
\- Whether the thermodynamic limit is justified.\
\- Whether the critical and infinite-volume limits are taken in the correct order.\
\- Whether constants depend improperly on temperature, scale, or volume.\
\- Whether smallness of low-order cumulants has been incorrectly promoted to functional control.\
\- Whether weak-coupling hypotheses have been applied to strong microscopic coupling without proof.\
\- Whether asymptotic errors are sufficiently summable.\
\- Whether a bound of the form O(1) has incorrectly been replaced by a convergent constant.\
\- Whether exact logarithmic coefficients have actually been established.\
\- Whether any proposed intermediate lemma effectively assumes the original conjecture.\
\
Where useful and feasible, formalise isolated crucial lemmas in Lean or another proof assistant. Do not introduce unproved axioms or proof placeholders and present them as verified mathematics.\
\
If the complete proof cannot be formalised, provide a detailed human-checkable mathematical proof.\
\
A second AI review is not sufficient evidence of correctness.\
\
\## 11. Secondary breakthroughs\
\
Only after completing or substantially resolving the primary problem, investigate whether the developed machinery also establishes:\
\
ξ(βc − t) ∼ B t⁻¹/² [log(1/t)]^(1/6),\
\
for a precisely specified correlation length, with B finite and strictly positive.\
\
Also investigate the predicted specific-heat correction proportional to [log(1/t)]^(1/3).\
\
Determine whether the methods extend to other finite-range ferromagnetic Ising-type systems.\
\
Do not claim these extensions without separately establishing their necessary hypotheses.\
\
\## 12. Final deliverables\
\
Produce a research manuscript suitable for examination by specialists in mathematical statistical mechanics and constructive quantum field theory.\
\
The manuscript must contain:\
\
\- A precise statement of every genuinely new theorem.\
\- A clear account of the relation to previous literature.\
\- Complete proofs, with all nonstandard estimates established.\
\- A description of the central original mathematical ideas.\
\- Explicit identification of any conditional results.\
\- A dependency graph separating proved results from conjectural ingredients.\
\- A detailed adversarial referee report.\
\- A concise assessment of the novelty and scientific significance.\
\
Conclude with exactly one of the following status classifications:\
\
A. Complete conjecture proved, subject to independent verification.\
\
B. Exact logarithmic exponent proved, but full asymptotic amplitude unresolved.\
\
C. Substantial original partial theorem proved.\
\
D. Conditional reduction or research programme established, with unresolved mathematical gaps.\
\
E. No verified original theorem obtained.\
\
Never select a stronger classification than the mathematics supports.\
\
Your highest priority is discovering correct, genuinely original mathematics. An honest partial breakthrough is vastly preferable to an impressive-looking invalid solution.\
\
Use the available computational budget intelligently and creatively. Begin the investigation.
