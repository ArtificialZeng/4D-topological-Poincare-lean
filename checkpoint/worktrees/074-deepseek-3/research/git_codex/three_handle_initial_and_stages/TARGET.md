# Actual p3 special-data collar extension, normalized at every original time

Write scope: this directory only. No old frozen source/cache/report, geometry
worker directory or Git operation is authorized. Source: Lashof, Aarhus1970,
printed316–317, initial short-time collar patch and good-position continuation.
The actual p2 proofs are adapted as recorded in template-provenance.json;
no p2 target object supplies a p3 theorem.

Use the genuine `LashofThreeHandleGeometry.Space = Side × Free`, with Side =
EuclideanSpace ℝ (Fin3), Free = EuclideanSpace ℝ (Fin1). Regions and InitialPatch
share namespace `LashofThreeHandleInitialPatch`. The five ordered modules are
ThreeHandleCollarRegions, ThreeHandleInitialPatch, ThreeHandleSeamGoodPosition,
ThreeHandleTwoStageExtension, ThreeHandleNormalizedExtension. Stages uses
namespace LashofThreeHandleStages, exactly the p2→p3 replacement.

Regions are actual opens/closed sets: M₁=(side<3/2,free<5/4),
D₂=(5/8<side<7/4,free<3/2), Qband=(11/16≤side≤13/16,free≤5/4),
innerAnnulus=(3/4<side and M₁). Prove compactness, closureD₂⊂collar,
attaching⊂D₂∩M₁, innerAnnulus⊂D₂, and the actual fixed-band implication.
These are available first to the separate model-self-compression consumer;
there is no duplicate region definition in that worker's directory.

Exact terminal target (all types refer to this same actual Space):

```lean
theorem exists_normalized_sample_handle_extension
    {Q : Type*} [TopologicalSpace Q] (k : ℕ)
    (W : TopologicalSpace.Opens Space) (hW : W ≤ collar)
    (hclW : closure (D₂ : Set Space) ⊆ W)
    (f : RegularFamily (Cube k) M₁ Q)
    (τ : collar → Q) (hτ : IsLocalHomeomorph τ)
    (h : C(((Cube k × unitInterval) × W), Space))
    (hinj : ∀ u, Injective (fun x : W => h (u,x)))
    (hland : ∀ u (x : W), h (u,x) ∈ collar)
    (hzero : ∀ x : W, h ((0,0),x) = x.val)
    (hfactor : ∀ p (x : W) (hx : x.val ∈ M₁),
      f.eval (p,⟨x.val,hx⟩) = τ ⟨h ((p,0),x),hland (p,0) x⟩) :
    ∃ N : TopologicalSpace.Opens Space, attaching ⊆ N ∧
      ∃ hNM : N ≤ M₁, ∃ hNW : N ≤ W,
        ∃ H : RegularFamily (Cube k × unitInterval) M₁ Q,
          (∀ p (x : M₁), H.eval ((p,0),x) = f.eval (p,x)) ∧
          (∀ p t (x : N),
            H.eval ((p,t),⟨x.val,hNM x.property⟩) =
              τ ⟨h ((p,t),⟨x.val,hNW x.property⟩),
                hland (p,t) ⟨x.val,hNW x.property⟩⟩)
```

The inputs explicitly retain the special-case whole M₁∩W factorization and
closureD₂⊂W. They do not include an ambient extension, compact support,
short-time size, patch, seam avoidance, full-time family or regularity of a
prospective glued family. hzero is only the original zero vertex, not the whole
front. Same f,h,τ and one original parameter are retained throughout.

Construction must genuinely produce compact support and whole-time ambient
extension from the already proved cubical C on this actual finrank4 source,
produce the first patch with real collar displacement avoiding that support,
produce the good-position cover from whole-seam avoidance, and concatenate the
two actual regular stages including at the joining face. One finite
intersection gives the common attaching germ, and the last time change
restores every ORIGINAL time t, not only scaled/subsampled times.

Nonvacuity: any k admits W=collar, h(p,t,x)=x,
with Q=Space and τ the collar subtype inclusion, and f the M₁ subtype-inclusion regular family; closureD₂⊂collar
is proved in Regions and the geometry's actual attaching set is nonempty.
The exact arbitrary special-data theorem is the deliverable, not a replacement
identity-only theorem.

Official4.35 empty own-prefix whole fresh5/all-owned, std3 and strict safety,
real loader/source/object hashes and precise prerequisite author/peer roles
are required. P3 geometry/q are separately author-fresh2/all83 pending peer;
old flat helpers retain their recorded conditional/provenance boundary.
This is a local special-data producer, not the general AgreeNear reduction,
finite-grid p3 lifting, full Lashof B, S2 or Poincaré.
