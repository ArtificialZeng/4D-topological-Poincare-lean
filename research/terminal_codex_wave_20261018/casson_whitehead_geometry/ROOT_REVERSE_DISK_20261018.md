# Root concrete reverse-disk calculation for the same frozen framing target

2026-10-18. This is a paper calculation by root, not a compiled theorem. It responds to consultation014 C's useful suggestion to bound the SAME fixed parallel by a disk and intersect the SAME core, so the homology calculation lands directly in the original core complement. Do not change either frozen curve, definition of ZeroFraming, or marking. Preserve/freeze your completed resume005 producers; the new disk can be the next phase after that checkpoint.

Use p=s+i t in the ordinary closed unit disk, eps=±1, rho=1+(s²-t²)/200, X=rho*s, Y=rho*t, M=1/2+Y/8+i eps*(X*Y+s*t/100)/8. Define G(p)=(sqrt(1-|M|²)*exp(i*(3π/2)*X), M). At boundary |p|=1 this is EXACTLY the already frozen reflected corrected parallel formula. Uniform |M|<1 follows from |s|,|t|≤1 and 199/200≤rho≤201/200. This constructs a disk MAP, no embedding needed.

An intersection with actual core(q), q=x+i y on circle, gives y=Y, x*y=X*Y+s*t/100, and x-X=(4/3)m for integer m. If t≠0, (x-X)*rho=s/100, hence |x-X|≤2/199<4/3, m=0, s=0; then x=0 and |y|=1, but y=t*(1-t²/200) has |y|<1 for |t|≤1 (including |t|=1), contradiction. Thus t=0 and y=0, x=±1.

Let cubic L(s)=s+s³/200, strictly increasing on [-1,1], endpoint values ±201/200. There are exactly four transverse parameter pairs: core x=1 with L(s)=1 or -1/3; core x=-1 with L(s)=-1 or +1/3. All four unique roots lie strictly inside (-1,1); no irrational closed expression is needed. The phase integers are respectively0,1,0,-1. Every other integer is excluded by the interval bound.

In the same accepted outward-positive cylindrical chart (angle,a,h), disk derivatives at t=0 are (omega*L'(s),0,0) and (0,rho/8,eps*s*(rho²+1/100)/8), where omega=3π/2. The positively oriented core tangent at q=x=±1 is (0,x/8,eps/8). The three-column determinant is
  eps*omega*L'(s)/64 * (rho - x*s*(rho²+1/100))
= eps*omega*L'(s)/64 * (rho*(1-x*L(s)) - x*s/100).
At L(s)=x the bracket=-x*s/100<0; at L(s)=-x/3 it is4rho/3-x*s/100>0. Therefore there are two -eps and two +eps signs, all nonzero, sum0. Source ordering/orientation should be rechecked with actual definitions; overall common sign does not affect cancellation.

This avoids the separate link-order symmetry/detection theorem. Remaining actual hard bridge: identify each excision local disk contribution with this signed SAME geometric meridian in the core complement; connect meridians using actual SignedClaspTube. Your new relative-homology/excision formula can be reused with this G and target core. No H1(complement)=Z or nonzero meridian theorem is required for the relation sum to vanish. Existing actual normal-correction H1 law remains a useful independent verified result, but the original signed-count direction need not force an Alexander-duality subproject.

Please assess this exact formula first rather than a broad alternate-route search. If valid, prioritize the new direct target-oriented disk and its finite-intersection/sign producer, then the actual local homology identification. Report any algebraic flaw precisely. Do not treat this note as a proved premise or insert an assumption for the wanted local class relation. Root keeps route selection; this is the proposed next concrete calculation, not a change of the original theorem.
