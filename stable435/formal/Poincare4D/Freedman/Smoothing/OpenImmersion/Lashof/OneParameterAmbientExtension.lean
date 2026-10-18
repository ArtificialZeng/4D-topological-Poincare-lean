import Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.RecenteredLocalAmbientExtension
import Poincare4D.Freedman.Smoothing.OpenImmersion.Ambient.AmbientHomeomorphRestriction
import Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.ParameterFibers
import Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.TimeCoverAssembly

noncomputable section
open Set Topology Function
open scoped ContinuousMap

namespace LashofOneParameterExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [LocallyCompactSpace E]

/-- An actual normalized path of injective maps on one Euclidean open source
has a common compactly supported ambient extension on any prescribed open
ambient environment containing all its values.  Agreement is on one actual
common open neighborhood of the original compact set. -/
theorem exists_one_parameter_ambient_extension
    (h4 : Module.finrank ℝ E = 4)
    (Ω U : TopologicalSpace.Opens E) (hUΩ : U ≤ Ω)
    (f : C(unitInterval × U,E))
    (hinj : ∀ t, Injective (fun x : U => f (t,x)))
    (hvalues : ∀ t x, f (t,x) ∈ Ω)
    (hzero : ∀ x : U, f (0,x) = x.val)
    (C : Set E) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ S : Set Ω, IsCompact S ∧ ∃ R : unitInterval → Ω ≃ₜ Ω,
      Continuous (fun z : unitInterval × Ω => R z.1 z.2) ∧
      Continuous (fun z : unitInterval × Ω => (R z.1).symm z.2) ∧
      R 0 = Homeomorph.refl Ω ∧
      (∀ t x, x ∉ S → R t x = x) ∧
      ∃ N : TopologicalSpace.Opens E, C ⊆ N ∧
        ∃ hNU : (N : Set E) ⊆ U, ∀ t (x : N),
          (R t ⟨x.val,hUΩ (hNU x.property)⟩).val =
            f (t,⟨x.val,hNU x.property⟩) := by
  classical
  choose K hK hKr V hv H hHp _hHip _hBase hFix N hCN hNU hAgree using
    fun s : unitInterval =>
      EdwardsKirbyLocalAmbientExtension.exists_recentered_local_ambient_extension
        h4 U f hinj C hC hCU s
  have hKΩ (s : unitInterval) : K s ⊆ Ω := by
    rintro y hy
    obtain ⟨x,rfl⟩ := hKr s hy
    exact hvalues s x
  let Ks : unitInterval → Set Ω := fun s => Subtype.val ⁻¹' K s
  have hKs (s : unitInterval) : IsCompact (Ks s) :=
    Ω.isOpenEmbedding'.isEmbedding.isInducing.isCompact_preimage' (hK s)
      (fun y hy => ⟨⟨y,hKΩ s hy⟩,rfl⟩)
  let Ho (s : unitInterval) : (V s × Ω) ≃ₜ (V s × Ω) :=
    AmbientHomeomorphRestriction.restrictFamily (H s) (hHp s)
      (fun p y hy => (hFix s p y hy).1) (hKΩ s)
  have hHop (s : unitInterval) : ∀ z, (Ho s z).1 = z.1 :=
    (AmbientHomeomorphRestriction.restrictFamily_properties (H s) (hHp s)
      (fun p y hy => (hFix s p y hy).1) (hKΩ s)).1
  let A (s : unitInterval) (p : PUnit.{1} × V s) : Ω ≃ₜ Ω :=
    ParameterHomeomorph.fiber (Ho s) (hHop s) p.2
  have hA (s : unitInterval) :
      Continuous (fun z : (PUnit.{1} × V s) × Ω => A s z.1 z.2) :=
    (ParameterHomeomorph.continuous_fiber (Ho s) (hHop s)).comp
      (continuous_fst.snd.prodMk continuous_snd)
  have hAi (s : unitInterval) :
      Continuous (fun z : (PUnit.{1} × V s) × Ω => (A s z.1).symm z.2) :=
    (ParameterHomeomorph.continuous_fiber_symm (Ho s) (hHop s)).comp
      (continuous_fst.snd.prodMk continuous_snd)
  have hAfix (s : unitInterval) (p : PUnit.{1} × V s) (x : Ω) (hx : x ∉ Ks s) :
      A s p x = x := Subtype.ext ((hFix s p.2 x.val hx).1)
  let Ms : unitInterval → TopologicalSpace.Opens U := fun s =>
    ⟨Subtype.val ⁻¹' (N s : Set E),(N s).isOpen.preimage continuous_subtype_val⟩
  let Cs : Set U := Subtype.val ⁻¹' C
  have hCM (s : unitInterval) : Cs ⊆ Ms s := fun _ hx => hCN s hx
  have hcover : univ ⊆ ⋃ s, (V s : Set unitInterval) := by
    intro t _
    exact mem_iUnion.mpr ⟨t,hv t⟩
  let L : PUnit.{1} → Ω ≃ₜ Ω := fun _ => Homeomorph.refl Ω
  let j₀ : PUnit.{1} × U → Ω := fun p => ⟨p.2.val,hUΩ p.2.property⟩
  let j : unitInterval → PUnit.{1} × U → Ω := fun s p => ⟨f (s,p.2),hvalues s p.2⟩
  let g : (PUnit.{1} × unitInterval) × U → Ω :=
    fun z => ⟨f (z.1.2,z.2),hvalues z.1.2 z.2⟩
  have hstart : ∀ p y, y ∈ (⊤ : TopologicalSpace.Opens U) →
      L p (j₀ (p,y)) = g ((p,0),y) := by
    intro p y _
    exact Subtype.ext (hzero y).symm
  have hagree : ∀ s p (t : V s) y, y ∈ Ms s →
      A s (p,t) (j s (p,y)) = g ((p,t.val),y) := by
    intro s p t y hy
    exact Subtype.ext (hAgree s t y hy)
  obtain ⟨S,hS,R,hR,hRi,hRfix,hRzero,⟨M,hCsM,_hMtop,hfinal⟩,_hidentity⟩ :=
    LashofTimeCoverAssembly.exists_family_of_open_cover
      Cs ⊤ (subset_univ _) V hcover Ms hCM ∅ isCompact_empty Ks hKs L
      continuous_snd continuous_snd (fun _ _ _ => rfl)
      A hA hAi hAfix j₀ j g hstart hagree
  let R₀ : unitInterval → Ω ≃ₜ Ω := fun t => R (PUnit.unit,t)
  let No : TopologicalSpace.Opens E :=
    ⟨Subtype.val '' (M : Set U),U.isOpenEmbedding'.isOpenMap _ M.isOpen⟩
  have hNoU : (No : Set E) ⊆ U := by
    rintro x ⟨y,_,rfl⟩
    exact y.property
  refine ⟨S,hS,R₀,?_,?_,hRzero PUnit.unit,?_,No,?_,hNoU,?_⟩
  · exact hR.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  · exact hRi.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  · exact fun t x hx => hRfix (PUnit.unit,t) x hx
  · intro x hx
    exact ⟨⟨x,hCU hx⟩,hCsM hx,rfl⟩
  · intro t x
    have hxM : (⟨x.val,hNoU x.property⟩ : U) ∈ M := by
      obtain ⟨y,hy,he⟩ := x.property
      have hxy : (⟨x.val,hNoU x.property⟩ : U) = y := Subtype.ext he.symm
      exact hxy ▸ hy
    exact congrArg Subtype.val (hfinal PUnit.unit t _ hxM)

end LashofOneParameterExtension
