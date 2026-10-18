import RelativeMorseCorrection
import SmoothProperExhaustion
import ActualStrongEndControl
import CappedBoundary

/-! Consume relative Morse correction on the genuine capped manifold with
boundary. The SAME global function supplies both entire end restrictions.
This is a compact-interior correction producer, not global Morseness. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.GlobalProperMorse
open Set Filter Function Topology DifferentialGeometry.Topology
open ProperCobordism ProperEndExhaustion ProperStrongEndControl ProperSmoothExhaustion
open DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff ContinuousMap

section Capped
variable {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] (U : TopologicalSpace.Opens P)
local instance : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
    (CappedCylinder (U : Set P)) := CappedBoundary.cappedChartedSpace U
local instance : IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
    (CappedCylinder (U : Set P)) := CappedBoundary.isManifold_capped U

/-- On the literal W, correct any compact interior K while preserving an open
neighborhood of L AND BOTH ENTIRE ENDS. Nondegenerate critical points of f
in the protected overlap K∩L are allowed. Properness is global. -/
theorem exists_capped_proper_morse_correction
    {f : CappedCylinder (U : Set P) → ℝ}
    (hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ f)
    (hp : IsProperMap f) {ε : CappedCylinder (U : Set P) → ℝ}
    (hε : Continuous ε) (hεpos : ∀ x, 0 < ε x)
    {K L : Set (CappedCylinder (U : Set P))}
    (hK : IsCompact K) (hL : IsCompact L)
    (hKI : ∀ x ∈ K, ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint x)
    (hmL : ∀ x ∈ K ∩ L, IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) f x →
      IsNondegenerateCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) f x) :
    ∃ g : CappedCylinder (U : Set P) → ℝ,
      ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g ∧ IsProperMap g ∧
      (∀ x, dist (g x) (f x) < min (ε x) 1) ∧
      HasCompactSupport (fun x => g x-f x) ∧
      tsupport (fun x => g x-f x) ⊆
        ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).interior (CappedCylinder (U : Set P)) \ L ∧
      (∃ N : Set (CappedCylinder (U : Set P)), IsOpen N ∧
        L ∪ range (bottom (U : Set P)) ∪ range (top (U : Set P)) ⊆ N ∧ EqOn g f N) ∧
      g ∘ bottom (U : Set P) = f ∘ bottom (U : Set P) ∧
      g ∘ top (U : Set P) = f ∘ top (U : Set P) ∧
      (∀ x ∈ K, IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x →
        IsNondegenerateCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x) ∧
      {x | x ∈ K ∧ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x}.Finite := by
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let V : Set (CappedCylinder (U : Set P)) := I.interior (CappedCylinder (U : Set P)) \ L
  have hV : IsOpen V := (I.isOpen_interior (n := ∞) (by simp)).sdiff hL.isClosed
  have houtside : ∀ x ∈ K, x ∉ V → IsCriticalPointAt I f x → IsNondegenerateCriticalPointAt I f x := by
    intro x hx hxV
    have hxL : x ∈ L := by by_contra hn; exact hxV ⟨hKI x hx,hn⟩
    exact hmL x ⟨hx,hxL⟩
  obtain ⟨g,hg,hgp,hclose,hc,hs,⟨N,hN,hVN,heq⟩,hm,hfinite⟩ :=
    exists_proper_relative_morse_correction hf hp hε hεpos hK hV hKI houtside
  have hBN : range (bottom (U : Set P)) ∪ range (top (U : Set P)) ⊆ N := by
    rw [← CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
    intro x hx
    apply hVN
    intro hxV
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint x).mp hxV.1 hx
  refine ⟨g,hg,hgp,hclose,hc,hs,⟨N,hN,?_,heq⟩,?_,?_,hm,hfinite⟩
  · rintro x ((hxL | hxB) | hxT)
    · exact hVN (fun hxV => hxV.2 hxL)
    · exact hBN (Or.inl hxB)
    · exact hBN (Or.inr hxT)
  · funext x; exact heq (hBN (Or.inl (mem_range_self x)))
  · funext x; exact heq (hBN (Or.inr (mem_range_self x)))

end Capped

/-- One original h,p cap and its SAME strong proper end deformations and E
receive a global smooth proper seed function. Every compact interior region
can be made Morse by a globally proper correction whose two entire end
restrictions remain those of THIS seed. No end Morseness is claimed. -/
theorem exists_actual_strong_proper_correction_seed
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M))
    (hc : letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M)) :
    ∃ U : TopologicalSpace.Opens ({p}ᶜ : Set M),
      (U : Set ({p}ᶜ : Set M)).Nonempty ∧ Nonempty (U ≃ₜ Euclidean4) ∧
      ∃ (a : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),({p}ᶜ : Set M)))
        (b : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),U))
        (R : (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))).HomotopyRel
          ((bottom (U : Set ({p}ᶜ : Set M))).comp a) (range (bottom (U : Set ({p}ᶜ : Set M)))))
        (S : (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))).HomotopyRel
          ((top (U : Set ({p}ᶜ : Set M))).comp b) (range (top (U : Set ({p}ᶜ : Set M)))))
        (E : CompactExhaustion (CappedCylinder (U : Set ({p}ᶜ : Set M)))),
        a.comp (bottom (U : Set ({p}ᶜ : Set M))) = ContinuousMap.id ({p}ᶜ : Set M) ∧
        b.comp (top (U : Set ({p}ᶜ : Set M))) = ContinuousMap.id U ∧
        IsProperMap (bottom (U : Set ({p}ᶜ : Set M))) ∧ IsProperMap (top (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap a ∧ IsProperMap b ∧ IsProperMap R ∧ IsProperMap S ∧
        (∀ n, StepControl (bottom (U : Set ({p}ᶜ : Set M))) (top (U : Set ({p}ᶜ : Set M)))
          R.toHomotopy.toContinuousMap S.toHomotopy.toContinuousMap (E n) (E (n+1))) ∧
        letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
        letI : ChartedSpace Euclidean4 U := TopologicalSpace.Opens.instChartedSpace (s := U);
        letI : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
          (CappedCylinder (U : Set ({p}ᶜ : Set M))) := CappedBoundary.cappedChartedSpace U;
        ∃ f : CappedCylinder (U : Set ({p}ᶜ : Set M)) → ℝ,
          ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ f ∧
          (∀ x, 0 ≤ f x) ∧ IsProperMap f ∧
          ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ (f ∘ bottom (U : Set ({p}ᶜ : Set M))) ∧
          IsProperMap (f ∘ bottom (U : Set ({p}ᶜ : Set M))) ∧
          ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ (f ∘ top (U : Set ({p}ᶜ : Set M))) ∧
          IsProperMap (f ∘ top (U : Set ({p}ᶜ : Set M))) ∧
          ∀ K L : Set (CappedCylinder (U : Set ({p}ᶜ : Set M))), IsCompact K → IsCompact L →
            (∀ x ∈ K, ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint x) →
            (∀ x ∈ K ∩ L, IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) f x →
              IsNondegenerateCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) f x) →
            ∃ g : CappedCylinder (U : Set ({p}ᶜ : Set M)) → ℝ,
              ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g ∧ IsProperMap g ∧
              (∀ x, dist (g x) (f x) < 1) ∧
              (∃ N : Set (CappedCylinder (U : Set ({p}ᶜ : Set M))), IsOpen N ∧
                L ∪ range (bottom (U : Set ({p}ᶜ : Set M))) ∪ range (top (U : Set ({p}ᶜ : Set M))) ⊆ N ∧ EqOn g f N) ∧
              g ∘ bottom (U : Set ({p}ᶜ : Set M)) = f ∘ bottom (U : Set ({p}ᶜ : Set M)) ∧
              g ∘ top (U : Set ({p}ᶜ : Set M)) = f ∘ top (U : Set ({p}ᶜ : Set M)) ∧
              (∀ x ∈ K, IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x →
                IsNondegenerateCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x) := by
  obtain ⟨U,hUn,hUe,_,_,_,_,a,b,R,S,E,hab,hbt,hi,hj,ha,hb,hR,hS,hE⟩ :=
    exists_actual_strong_controlled_ends h p
  refine ⟨U,hUn,hUe,a,b,R,S,E,hab,hbt,hi,hj,ha,hb,hR,hS,hE,?_⟩
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M) := hc
  let : ChartedSpace Euclidean4 U := TopologicalSpace.Opens.instChartedSpace (s := U)
  let : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
    (CappedCylinder (U : Set ({p}ᶜ : Set M))) := CappedBoundary.cappedChartedSpace U
  let : IsManifold ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
    (CappedCylinder (U : Set ({p}ᶜ : Set M))) := CappedBoundary.isManifold_capped U
  let : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  let : LocallyCompactSpace ({p}ᶜ : Set M) := ChartedSpace.locallyCompactSpace Euclidean4 ({p}ᶜ : Set M)
  let : LocallyCompactSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) := (isOpen_capped U.isOpen).locallyCompactSpace
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  obtain ⟨f,hf,hn,hp,_⟩ := exists_nonnegative_smooth_proper I (M := CappedCylinder (U : Set ({p}ᶜ : Set M)))
  have hbottom : ContMDiff (𝓘(ℝ,Euclidean4)) I ∞ (bottom (U : Set ({p}ᶜ : Set M))) := by
    apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _).mp
    exact contMDiff_id.prodMk contMDiff_const
  have htop : ContMDiff (𝓘(ℝ,Euclidean4)) I ∞ (top (U : Set ({p}ᶜ : Set M))) := by
    apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen U) _).mp
    exact contMDiff_subtype_val.prodMk contMDiff_const
  refine ⟨f,hf,hn,hp,hf.comp hbottom,hp.comp hi,hf.comp htop,hp.comp hj,?_⟩
  intro K L hK hL hKI hmL
  obtain ⟨g,hg,hgp,hclose,_,_,hfix,heB,heT,hm,_⟩ := exists_capped_proper_morse_correction U hf hp
    (ε := fun _ => (1:ℝ)) continuous_const (fun _ => zero_lt_one) hK hL hKI hmL
  exact ⟨g,hg,hgp,by simpa using hclose,hfix,heB,heT,hm⟩

end Poincare4D.GlobalProperMorse
