# Averaged ordered prices on a random depleted graph

These estimates are on the core route through Sections 11 and 15. The full-volume
Palm component is sampled at its original law, even while the contact is
evaluated in a finite box. Both estimates retain the earlier disconnection
inside the old price. This note describes the intermediate results before
choosing asymptotic scales. Names below are in `IsingLattice.Narrow` unless
qualified.

## Why the law of the holes matters

Let $P$ be the full Palm set at zero. It is a cluster under *two* independent
terminal currents. Given a distant mark $v$, the inverse multiplicity in the
ordered deletion loss tests a second local set against
$P\cap(v+\Lambda_m)$. The other current law has already been peeled away
from the actual deletion graph and estimated by the local reference kernel
$\nu_v$ at cost `firstBound`. The reciprocal test is a function of the
sampled set and cannot be replaced by a fresh Palm draw without a comparison.

For a finite volume and any nonnegative terminal weights with the two relevant
rows at most one, `IsingCurrent.Price.Reversed.inverse_visit` gives
\[
 \mathbb E\,[1_{v\in P}\int |H\cap P\cap(v+\Lambda_m)|^{-1}\,d\nu_v(H)]
 \le 2p(\operatorname{pairInverse}(\nu_v)+\varepsilon)+2h_v^2 .
\]
On the left the law is finite and may have mass below one. Here $p$ is the
ambient pin denominator, $\varepsilon$ its local comparison price and $h_v$
the weighted single-current hit mass of the window. Every reciprocal uses the
convention $0^{-1}=0$. On the marked event the local component at $v$ and
the reference component both contain $v$ on support.

* `RemoteVisit` applies `test_remote_local` before any normalization. The
  two equal-root terms are switched by `weighted_visit` and the source pin
  is reversed inside the test using `ProductGap.inner`. The two other
  source currents contribute their unchanged row masses at most one.
  The local component at $v$ is contained in $P\cap(v+\Lambda_m)$. Reducing
  to it can only increase the reciprocal on the marked event.
* `RemoteLimit` specializes to the finite graph `spinGraph S` with both
  weights $1/\chi_\gamma$ and $p=G_\gamma(v)$. For
  $|v|\ge D\ge4m$ and $G_\gamma(v)(1+|v|)^2\ge q>0$, `score_hit_loss` pays
  $2h_v^2\le p\,2 H_m^2/[q(1+D)^2]$, with $H_m$ the explicit
  `hitNumerator` from `hitbox_row`. This is the only relative use of
  the absolute peel error. The uniform signed unit-test bound `true_test`
  uses the $\ell^1$ difference between the finite and infinite laws. For
  a fixed finite set of admissible marks, choose the volume large enough
  that this is at most $p\tau$ at every mark. `score_eventually` therefore
  holds for the *true* $P$, with a volume-dependent reciprocal kernel.
* `RemoteSum` integrates $Y(P)=\sum_{v\in V}G_\gamma(v)\,\mathrm{score}_v(P)$
  over the fixed Palm law. For $V$ outside $\Lambda_{D+m}$ the whole test
  reads only $P\setminus\Lambda_D$. Its second moment is bounded by
  $6B_\gamma^2$ via the ordinary weighted visits after reflecting the
  marks. For $0\le f\le1$ reading only $P\cap\Lambda_r$,
  `side_mixed` gives
  \[
   \mathbb E[Y f]\le
   \mathbb E[f]\, Z \sum_{v\in V}G_\gamma(v)^2
     + C\delta+6B_\gamma^2/C.
  \]
  Here $\mathbb E\,\mathrm{score}_v\le ZG_\gamma(v)$, $\delta$ is the
  price of the joint Palm split and $C>0$ caps $Y$ during this comparison.
  The cap is removed under the original law. No conditional centering
  or division by a survival probability occurs.

## Costs at fixed incident interpolation parameter

Fix the temperature $\gamma>0$, a finite $S$ containing zero, a bond with
both roots at $\ell^1$ distance at most one, and $u\in[0,\gamma]$.
Every bond incident to zero has strength $u$ before site deletion.
The actual holes are the lexicographically earlier points of $P$ inside
$\Lambda_w$ or outside $\Lambda_R$. The prospective extra holes are
those in $\Lambda_R\setminus\Lambda_w$. At radius $d$ the earlier density
$f(P)$, called `Gest.early`, only removes the earlier points of
$P\cap\Lambda_r$, where $r<w$. Both masks always test their own root and
terminal. A deleted root in the earlier graph forces the later corresponding
losses to be zero.

* `PriceProfile` proves ordering of the strengths and masks, monotonicity
  of the continuation row at each fixed additional removed component,
  exact read support and the remote and inner bond conditions. The comparison
  does not assert monotonicity of the disconnection under deletion.
* `PriceRoots` uses $G_\gamma(v-a)\le K G_\gamma(v)$ and the reverse
  comparison for every incident root $a$, with $K$ uniform for
  $\gamma\ge\beta_0>0$. The threshold $q=4K\xi$ at $v$ makes
  $\xi$ admissible at all shifted marks. The common pin comparison uses
  radius $i$, remote cut $j$, and mark window $m$.
* `PriceBand` retains marks further than $N$ from both radial boundaries,
  with first-coordinate modulus greater than $N$. In the ordered loss
  this gives a window free of the actual deletions, and the portion
  of $P$ read at the mark consists only of extra holes. In the intersection
  loss the mark can be near an actual hole. `PriceNoise` discards such
  marks by the full-law visit bound $2G_\gamma(x)$, at cost at most
  $(2N+1)^4\,2I/(1+D)^2$ times the spin sum. Here $I$ is an infrared
  constant and $D+N$ lies below the inner edge of the band.
* `PriceStrip` sums over the rejected radial strips, coordinate slab,
  distant tail and weak marks. For $N\le D\le w$, $w+N\le R$, cutoff
  $0<A\le 2^n$ and threshold $q$, the deterministic lost spin sum is at most
  \[
    3000 I^2(1+N)/D + I\chi_\gamma/A^2
          + (q/2)(81+625n+B_\gamma).
  \]
  The intersection band may use different endpoints with the same
  lower bound $D+N$. Its upper radius also retains an $N$-strip.
* `PriceLoss` and `PriceAt` give both pointwise estimates using the
  unnormalized prices `MarkScale.ordered` and `MarkScale.between`.
  `PriceAverage` and `PriceControl` integrate them before any comparison
  to the old charge. For a band spin sum at most $H$ the common coefficient
  of $\mathbb E[f]$ is $K^2 H Z$. With deterministic omission $b$, the
  side error is $K(C\delta+6B_\gamma^2/C+2H\,\mathrm{firstBound}+2b)$.
  The intersection error is
  $K^2(H\,\mathrm{priceError}+b+H\,\mathrm{noise})$.
* `uniform_price` in `PriceUniform` supplies `BandControl` in every
  sufficiently large finite volume. It displays all pin, gap, path,
  reciprocal, separation and scalar error inputs. The marks, threshold
  and physical temperature are fixed before the volume threshold.
* `BandControl.full` in `FullPrice` may choose both outer radii beyond
  the largest site of the volume. `extend_full` costs one intersection
  estimate and its two detour comparisons. `addcost` costs two ordered
  estimates. Only the common earlier density is flipped to combine them.
  Thus coefficient $\theta$ and absolute error $\eta$ per price yield
  $3\theta$ and $3\eta+\mathrm{routeError}$ in `FullAt`, at each
  interpolation parameter. This is the input to the separate charge
  integration step.

## Verification and scope

Each named file passed `lake env lean -j1` as a draft and then
`lake build Ising4D.formal.<module>` with exit code zero on the pinned
Lean 4.19.0 project. The additional declaration-type, definition and
transitive-axiom audit ran on the published module files.

Across the fourteen modules the audit inspected 71 public theorem types
and 24 other public declarations. Both runs exited zero. All 95 reports
gave only `propext`, `Classical.choice` and `Quot.sound`. This verifies
the formal implications. In particular `uniform_price` still needs its
displayed model and scalar estimates to obtain `prop:narrow`.
