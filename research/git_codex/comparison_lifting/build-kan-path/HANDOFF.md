# Kan path lifting — actual source compile completed

Only new mathematical file: `../KanPathLifting.lean`, namespace
`LashofKanPathLifting`. Source SHA256
`b15fc70be23793616fd89d0d46e80f2a0712403651c28fa2c14470065b52707d`.
Official Lean4.35 complete-source build EXIT0, zero diagnostics; successful
raw log is `attempt02.log`, exact command/environment/source/object recorded in
`run.json`. Initial elaboration errors and source snapshot are preserved as
attempt01. Terminal reader EXIT0 prints precisely propext, Classical.choice,
Quot.sound for each of the three public theorems. The identity-fibration
literal consumer compiled in that reader. No inherited-library audit, all-owned
census, reference source rebuild, Git mutation or groupoid module was performed.

Mathlib already has the actual general result:
`SSet.horn.IsCompatible.exists_lift` / `lift` / `δ_lift` / `lift_comp`,
`Mathlib/AlgebraicTopology/SimplicialSet/CategoryWithFibrations.lean:147–169`.
It applies to a Kan fibration p without requiring E or B individually Kan.
The endpoint theorem below specializes that existing result, with no claim
that this is a new underlying horn-filling proof. The new triangular consumer
assembles two actual lifted faces using `horn₂₁.isPushout`, constructs the
commutative lifting square and uses the native fibration RLP.

Stable APIs, all with `{E B:SSet}` and `p:E⟶B`, `[Fibration p]`:

1. `exists_edge_lift p b j x hx`, where `b:Δ[1]⟶B`, `j:Fin2`,
   `x:Δ[0]⟶E`, `hx:x≫p=δj≫b`, returns
   `∃a:Δ[1]⟶E, δj≫a=x ∧ a≫p=b`.
   `j=1` specifies the SOURCE; `j=0` the TARGET.
2. `exists_triangle_lift p b a01 a12 hjoin h2 h0` returns an entire
   `t:Δ[2]⟶E`, with `δ2≫t=a01`, `δ0≫t=a12`, `t≫p=b`.
   Input hjoin is the genuine endpoint equality `δ0≫a01=δ1≫a12`;
   h2/h0 assert precisely their projected faces of the original base triangle.
3. `exists_right_homotopy_lift p a b h2 h0` constructs the second lifted edge
   a' AND the full lifted triangle t. It preserves BOTH original endpoints
   (`δ1≫a'=δ1≫a`, `δ0≫a'=δ0≫a`), with
   `a'≫p=δ1≫b`, `δ2≫t=a`, `δ0≫t=σ0≫δ0≫a`, `δ1≫t=a'`, `t≫p=b`.
   h2 projects a to the base δ2 edge; h0 says its actual constant target edge
   projects to the base δ0 edge. That constant lifted edge is constructed
   here, not assumed as a desired unknown lift.

This is genuine simplicial Kan lifting, not covering-space path lifting. It
never asserts that arbitrary two prescribed points over the endpoints have a
connecting lift. Vertices can be converted to `Δ[0]` morphisms using the
existing yonedaEquiv; root is separately constructing arbitrary fundamental-
groupoid-arrow lifting by hom_rec (edges/inverses/composites). Do not duplicate
that bridge in this file.

Remaining exact-homotopy boundary: theorem3 handles a SPECIFIED triangular
right homotopy. It is not a proof that every topological homotopy is a single
2-simplex, a complete relative cylinder lifting theorem, or the full comparison
statement at Lashof printed306. Any comparison using equality of groupoid
classes must still supply its actual class/representative bridge or recursion;
root's groupoid module is the assigned consumer. No full B/S2 assertion.

Actual new object prefix: `build-kan-path/objects`.
No further edits are planned; root coordinates the commit.
