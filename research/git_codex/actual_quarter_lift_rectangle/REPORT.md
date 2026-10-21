# Actual quarter-lift rectangle and prism: author compiled

Mathematical author: Codex root. Input is the literal original quarterLift used by quarterMap, with x in[0,1/2], y in[-1/2,0] and norm>=1/40. No disk/cell/homeomorphism certificate is assumed.

The explicit map uses u=x/(x-y), positive mass=x-y and direction d(u)=(u,-(1-u)). For u in[0,1], radial mass ranges from(1/40)/norm(d(u)) to(1/2)/max(u,1-u); these endpoints are continuous and strictly separated. Linear interpolation by v in[0,1] gives the actual source point. Inverse, continuity, injectivity and surjectivity are proved; compact-to-T2 supplies the genuine rectangleHomeomorph:(Icc01 x Icc01) homeomorphic to original quarterLift. No argument branch, new quotient or new floor map is introduced.

Exact markings: v0 iff original norm1/40, v1 iff max(re,-im)=1/2, u0 iff re0, u1 iff im0. The v1 edge splits at u1/2 into the two different original rectangle sides. Three actualcorner formulas bind -I/2,1/2-I/2,1/2. Product with original unit clock gives prismHomeomorph and exact correspondence of the actual five source-edge faces plus two time ends with all six cube faces. This is a source closed-cell model for the active marked 3D extension consumer, not FullProductExists.

Official Lean4.35 RayCoordinates002/Rectangle001/Boundary002 all exit0 with empty logs and matched before/after sources. ONE final Audit001 covers ALL91 owned declarations (including generated helpers),19 explicit printaxioms queries, standard propext/Classical.choice/Quot.sound only and safety checks. No dependencies rebuilt. Earlier failed receipts retained but not used as acceptance evidence. Independent mathematical review awaits substantive marked3D assembly, and original Poincare remains incomplete.
