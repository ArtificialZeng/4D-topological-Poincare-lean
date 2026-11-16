# Continuation 4 proof plan — exact frozen target, 2026-11-16

Checked SmallIsotopy, FixesNear, SheetTransverse, NormalOnDisk and the exact disk target.
Accepted exit-0 sources/objects and GPLStatements remain read-only.

The user's stability/bump plan is sound in principle. A direct localized
regular-value argument handles the same transition region without a new
quantitative C¹-stability estimate:

1. Let A = f '' disk \ U. It is compact and disjoint from closed F.
   Choose a compactly supported smooth 0≤ψ≤1 with ψ=1 on A and
   tsupport ψ disjoint F. Use compact/open separation and smooth Urysohn.
2. Put β(z)=ψ(f z), and Q(z,w)=β(z)⁻¹ • (g w−f z).
   On the open set Ω={β(z)≠0}, Q is differentiable. Equal-dimension Sard
   applied to its critical set gives an arbitrarily small regular v.
3. At an incidence of f_v=f+β•v with g, and β≠0, differentiate
   β • Q = g−f. The kernel of the sheet derivative is carried to the
   kernel of DQ by (u,w)↦(−u,w). Thus regularity forces SheetTransverse.
4. If β=0, global nonnegativity gives Dβ=0 (Fermat). Then f_v=f and
   Df_v=Df there. Since ψ=1 on A, such a point is in U, and the original
   prepared transversality applies. This includes all cutoff transitions.
5. Use the accepted native_supported_isotopy with
   norm(v)<min ε (1/(L+1)); choose K=tsupport ψ. Both maps fix Kᶜ,
   a fixed open neighbourhood of F. The terminal sheet equals f_v globally.
6. Convert SheetTransverse to nonzero determinant of the difference map;
   accepted finite_regular_fiber applies on the compact disk×disk.

No nesting of U₁/U₂, explicit minimum m, or GPLStable lemma is required by this
route: it treats nonzero cutoff values by Sard, rather than treating them as
small perturbations of the already transverse region. It does not weaken or
change the frozen statement. The same exact SmallIsotopy/FixesNear outputs
and finite ALL-incidence conclusion remain required.
