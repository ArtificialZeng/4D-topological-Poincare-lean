# Thin real arbitrary-target p2/p3 original cubical consumers

Only this new directory is written. Original/frozen physical sources, sample
proofs, finite grid, restoration, caches and canonical/Git state remain read-only.
Source basis: Lashof Aarhus1970 printedpp312–317, especially p313 arbitrary Q
and the published whole-front/common-attaching-germ relative handle problem.

Two actual sources GenericIndexTwoHandle / GenericIndexThreeHandle. Namespaces
LashofGenericIndexTwo / LashofGenericIndexThree. Each defines the literal old
CubicalIndex{Two,Three}HandleInput with ONLY target generalized to Q, and proves:

```lean
-- TwoHandle Space is literal Plane×Plane; ThreeHandle Space is literal
-- EuclideanSpace ℝ(Fin3)×EuclideanSpace ℝ(Fin1). Each namespace uses its OWN
-- unchanged expanded/core/attaching/outerAttaching/collar definitions.
theorem exists_original_cubical_handle_extension
    {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    (k : ℕ) (U : Opens Space)
    (hUE : (U:Set Space)⊆expanded) (houter : outerAttaching⊆U)
    (f : RegularFamily (Cube k) expanded Q)
    (g : RegularFamily (Cube k×unitInterval) U Q)
    (hfg : AgreeNear attaching f.eval (g.along(front k))) :
    ∃(N:Opens Space)(hMN:core⊆N)(hNE:(N:Set Space)⊆expanded)
      (F:RegularFamily(Cube k×unitInterval)N Q),
      (∀p(x:N),F.eval((p,0),x)=f.eval(p,⟨x.val,hNE x.property⟩)) ∧
      AgreeNear attaching F.eval g.eval
```

No hmodel, wanted family/certificate, global target chart or global injection
input. Existing exists_straightened_front and restore_handle_extension are
ALREADY Q-generic. Existing exists_model_family_extension is ALREADY T2 Q-generic.
The new proof uses the actual first source compression e from original AgreeNear,
pulls the SAME f/g to the model by e, calls the real model producer, and restores
through the SAME e. This first e only maps expanded into expanded; actual open
image restoration needs no onto-expanded assertion. The different onto-collar
model self-compression d remains inside the old model proof, not reimplemented.

Provide actual cubical_index_two_handle Q / cubical_index_three_handle Q,
literal original inclusion input witnesses for every k, and exact definitional
physical-target specializations to the old fixed-Space public Props. Consumers
are root's actual horn-parameter reparameterization then the local handle B
problem; no general-source B/S2/Poincare is claimed by these two adapters.

Use exact independent p2 full-binding/restoration and p3 lifting producer objects.
Inherited generic338 author-only/pending opposite and other old dependency statuses
are retained. Author official435 emptyfresh2/all-owned/std3/safety and actual
source/main-object/loader locks are required, followed separately by independent
review; no old full-library rebuild or canonical promotion is claimed.
