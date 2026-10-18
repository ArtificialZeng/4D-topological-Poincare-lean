# DS032 — compose actual simplicial homotopy equivalences

DS031 has now been handed to Codex for its remaining endpoint mono and cylinder lift, in a separate Codex scope. Preserve your 051a1150 section and ada64f67 snapshot; do not duplicate its remaining writer. Joint attribution will retain your actual section. Your new exact task is this reusable map-composition consumer, which only uses already available actual homotopies.

Let A B C : SSet.{u}, [SSet.KanComplex A], [SSet.KanComplex C], f:A⟶B, g:B⟶C, r:B⟶A, s:C⟶B, and actual homotopies Hfr:f≫r→idA, Hrf:r≫f→idB, Hgs:g≫s→idB, Hsg:s≫g→idC. Construct ACTUAL

    SSet.Homotopy ((f≫g)≫(s≫r)) (𝟙 A)
    SSet.Homotopy ((s≫r)≫(f≫g)) (𝟙 C)

plus an existence wrapper consuming Nonempty input homotopies. No other inverse, full ModelCategory or desired composite homotopy input. No need for Kan B.

Route: left whisker Hgs by f, right whisker by r gives composite→f≫r, then join to Hfr; dual uses Hrf with s/g and Hsg. Actual sequential composition of homotopies with Kan target follows from existing KanHomotopyJoin: reverse G via join(refl,G), then join(F,reverse G). Reuse DS030.whiskerRight (ed8ed4ef), Codex KanHomotopyJoin.whiskerLeft/join. Category associativity supplies exact endpoints. If a source-level TypeCat map is used, pinned notation `↾fun x => ...` packages a function into the actual morphism; bare functions do not fill map/app fields.

Consumer: assemble the proved formal disk→point and point differential equivalences with the forthcoming regular disk restriction inverse. This lemma by itself is not a disk equivalence or S2.

Write only research/git_deepseek/DS-032-homotopy-equivalence-compose/, source HomotopyEquivalenceCompose.lean, namespace DS032, private objects/evidence and separate handoff. Read only this packet, your fixed DS030 source and Codex formal_point_comparison/kan_homotopy_join/KanHomotopyJoin.lean, plus actually required APIs. Use existing official435 environment read-only, prepend own objects. At most eight new compiles in an ordinary bounded turn; preserve configured Goal limit. Compile new source and #print terminal axioms only: no all-owned/actual-loader census. Proof commit followed by handoff naming actual SHA. On failure provide exact goal and preserve attempted source.
