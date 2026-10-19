# P2 model-window self compression

For arbitrary opens D,B in the SAME Space=Euclidean2×Euclidean2, with core⊆D and attaching⊆B, construct a whole-space homeomorphism d with d''core=core, attaching fixed pointwise, d''expanded=expanded, d''collar=collar, MapsTo d(closureM₁)D and MapsTo d(closureW₀)B. No expected compression/factorization/output-family certificate input. The side radial map must be proved continuous at0 with a genuine inverse; all reverse image directions are essential. Real consumer is the fixed factorization chart for p2 finite parameter assembly. Published source: Lashof pp313–317 and accepted p1 ModelWindowSelfCompression mechanism. Only new directories are written; old/canonical/reference/cache/Git stay readonly.

Exact terminal (all fields proved):

```lean
theorem LashofTwoHandleModelSelfCompression.exists_model_window_self_compression
    (D B : TopologicalSpace.Opens Space)
    (hMD : core ⊆ D) (hXB : attaching ⊆ B) :
    ∃ d : Space ≃ₜ Space,
      d '' core = core ∧
      (∀ x ∈ attaching, d x = x) ∧
      d '' (expanded : Set Space) = expanded ∧
      d '' (collar : Set Space) = collar ∧
      MapsTo d (closure (M₁ : Set Space)) D ∧
      MapsTo d (closure (W₀ : Set Space)) B
```

Actual input witness: D=expanded using core_subset_expanded and B=collar using attaching_subset_collar. The attaching set is itself nonempty by the original geometry theorem. No hypothetical deformation or desired homeomorphism input. The new scalar radius map fixes every r≤1/2 and r≥2 and r=1; its honest Plane lift is identity near0, with explicitly proved inverse. This is consumed by the whole product d in the terminal, not left as an unused radius wrapper.
