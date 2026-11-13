import BetaCappedLayer
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaLocalization

/-- Infinite layer pasting, with source majorants and exact wall/collar agreement. -/
theorem betaLocalization_holds : betaLocalizationTarget := by
  intro X Y _ _ q A hproper hsur G caps η hη hp
  classical
  let R : ℕ → Set X := fun n => q ⁻¹' G.band n
  have hex : ∀ n, ∃ e : ↥(R n) ≃ₜ ↥(G.band n),
      (∀ x : ↥(R n), dist (q x) (e x : Y) < η x) ∧
      ∀ x : ↥(R n), (x : X) ∈ A ∨ q x ∈ G.wall n → (e x : Y) = q x := by
    intro n
    exact capped_layer_majorant q (G.band n) (G.wall n) A
      (hproper.isCompact_preimage (G.compact n)) (caps n)
      (fun x => η x) (hη.comp continuous_subtype_val) (fun x => hp x)
  choose e he hfix using hex
  have hR : ∀ n, IsClosed (R n) := fun n => (G.closed n).preimage q.continuous
  have cR : ⋃ n, R n = univ := by
    ext x
    constructor
    · exact fun _ => mem_univ _
    · intro _
      obtain ⟨n,hn⟩ := mem_iUnion.1 (G.cover ▸ mem_univ (q x))
      exact mem_iUnion.2 ⟨n,hn⟩
  have agree : ∀ i j x (hi : x ∈ R i) (hj : x ∈ R j),
      (e i ⟨x,hi⟩ : Y) = (e j ⟨x,hj⟩ : Y) := by
    intro i j x hi hj
    by_cases hij : i = j
    · subst j; rfl
    rw [hfix i ⟨x,hi⟩ (Or.inr (G.overlap i j hij ⟨hi,hj⟩)),
      hfix j ⟨x,hj⟩ (Or.inr (G.overlap j i (Ne.symm hij) ⟨hj,hi⟩))]
  have reflect : ∀ i j (x : ↥(R i)), (e i x : Y) ∈ G.band j → (x : X) ∈ R j := by
    intro i j x hx
    by_cases hij : i = j
    · subst j; exact x.2
    have hw : (e i x : Y) ∈ G.wall i := G.overlap i j hij ⟨(e i x).2,hx⟩
    obtain ⟨z,hz⟩ := hsur (e i x)
    have hzi : z ∈ R i := by change q z ∈ G.band i; rw [hz]; exact (e i x).2
    have hzf := hfix i ⟨z,hzi⟩ (Or.inr (hz ▸ hw))
    have heq : e i x = e i ⟨z,hzi⟩ := Subtype.ext (by rw [hzf,hz])
    have hxe : (x : X) = z := congrArg Subtype.val ((e i).injective heq)
    change q (x : X) ∈ G.band j
    rw [hxe,hz]
    exact hx
  obtain ⟨H,hH⟩ := AnnularLayers.paste_closed R G.band hR G.closed cR G.cover
    (G.locallyFinite.preimage_continuous q.continuous) G.locallyFinite e agree reflect
  refine ⟨H,fun x => ?_,fun x hx => ?_⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.1 (cR ▸ mem_univ x)
    rw [hH i ⟨x,hi⟩]
    exact he i ⟨x,hi⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.1 (cR ▸ mem_univ x)
    rw [hH i ⟨x,hi⟩]
    exact hfix i ⟨x,hi⟩ (Or.inl hx)
end Poincare4D.BetaLocalization
