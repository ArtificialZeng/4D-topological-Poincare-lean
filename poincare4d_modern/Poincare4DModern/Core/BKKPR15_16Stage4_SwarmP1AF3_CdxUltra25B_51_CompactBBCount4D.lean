import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_50_ExactBBBurden4D

/-! The pointwise lower bound for unavoidable bad-partner punctures
induces an exact finite minimization on each compact region. A single
preferred selection attains all those minima simultaneously; moving or
adding only preferred endpoints cannot change the compulsory part. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {Idx : Type} {K_obs : Set M}
  {b : Idx → FramedDiskBoundary M K_obs}
  {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
  {orient : SmoothOrientation4D M}
  {Z_open : Set M} {Z_core : Idx → Set M}
  {G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core}
  (bad : Idx → Bool)

def cdxUltra25B_caseBImage (S : Extra05EPunctureSelection G) : Set M :=
  Set.range (fun p : CdxUltra25BBadPuncture S bad =>
    cdxUltra25B_puncturePoint S p.1)

theorem cdxUltra25B_localized_caseBImage_finite
    (S : Extra05EPunctureSelection G) {L : Set M} (hL : IsCompact L) :
    (L ∩ cdxUltra25B_caseBImage bad S).Finite := by
  let Near := {x : Idx | (Set.range (G.C x).disc.framing ∩ L).Nonempty}
  have hf : Near.Finite := extra05E_lf_finite_inter_compact G.lf hL
  have hFinite : (⋃ x ∈ Near, (G.C x).disc.core '' (S.P x : Set ClosedD2)).Finite :=
    hf.biUnion fun x _ => (S.P x).finite_toSet.image _
  apply hFinite.subset
  rintro _ ⟨hL',⟨⟨⟨x,u⟩,hp⟩,rfl⟩⟩
  have hx : x ∈ Near := ⟨(G.C x).disc.core u.1,
    (G.C x).disc.range_core_subset ⟨u.1,rfl⟩,hL'⟩
  exact mem_iUnion₂.mpr ⟨x,hx,u.1,u.2,rfl⟩

theorem cdxUltra25B_localized_BBPointSet_finite
    {L : Set M} (hL : IsCompact L) :
    (L ∩ cdxUltra25B_doublePointSet G bad).Finite := by
  obtain ⟨S⟩ := extra05E_select_punctures_of_generic G
  exact (cdxUltra25B_localized_caseBImage_finite bad S hL).subset
    (inter_subset_inter_right L (cdxUltra25B_doublePoint_subset_badPunctureImage bad S))

/-- The local image cardinality equals the actual number of bad-partner
punctures whose puncture points lie in that region: no multiplicity is
hidden by using ambient points instead of parameter labels. -/
theorem cdxUltra25B_localized_caseBImage_card
    (S : Extra05EPunctureSelection G) (L : Set M) :
    Nat.card {p : CdxUltra25BBadPuncture S bad //
      cdxUltra25B_puncturePoint S p.1 ∈ L} =
      (L ∩ cdxUltra25B_caseBImage bad S).ncard := by
  let f : {p : CdxUltra25BBadPuncture S bad //
      cdxUltra25B_puncturePoint S p.1 ∈ L} →
      ↥(L ∩ cdxUltra25B_caseBImage bad S) :=
    fun p => ⟨cdxUltra25B_puncturePoint S p.1.1,p.2,⟨p.1,rfl⟩⟩
  have hFi : Function.Injective f := by
    intro p q h
    exact Subtype.ext (Subtype.ext
      (cdxUltra25B_puncturePoint_injective S (congrArg Subtype.val h)))
  have hFs : Function.Surjective f := by
    rintro ⟨m,hmL,⟨p,hp⟩⟩
    change cdxUltra25B_puncturePoint S p.1 = m at hp
    refine ⟨⟨p,?_⟩,Subtype.ext hp⟩
    rw [hp]
    exact hmL
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr (Equiv.ofBijective f ⟨hFi,hFs⟩)

/-- Exact lower bound for every selection on a compact region. -/
theorem cdxUltra25B_localized_caseB_minimal
    (S : Extra05EPunctureSelection G) {L : Set M} (hL : IsCompact L) :
    (L ∩ cdxUltra25B_doublePointSet G bad).ncard ≤
      Nat.card {p : CdxUltra25BBadPuncture S bad //
        cdxUltra25B_puncturePoint S p.1 ∈ L} := by
  rw [cdxUltra25B_localized_caseBImage_card bad S L]
  exact Set.ncard_le_ncard
    (inter_subset_inter_right L (cdxUltra25B_doublePoint_subset_badPunctureImage bad S))
    (cdxUltra25B_localized_caseBImage_finite bad S hL)

/-- One choice, not a different choice on each compact set, attains
the geometric lower bound on every compact region (in fact on all
regions at the level of image sets). -/
theorem cdxUltra25B_exists_simultaneous_compact_optimum :
    ∃ S : Extra05EPunctureSelection G, ∀ L : Set M,
      Nat.card {p : CdxUltra25BBadPuncture S bad //
        cdxUltra25B_puncturePoint S p.1 ∈ L} =
        (L ∩ cdxUltra25B_doublePointSet G bad).ncard := by
  obtain ⟨S,hPref⟩ := cdxUltra25_preferred_puncture_selection_exists G bad
  refine ⟨S,fun L => ?_⟩
  rw [cdxUltra25B_localized_caseBImage_card bad S L]
  unfold cdxUltra25B_caseBImage
  rw [cdxUltra25B_preferred_badPunctureImage_eq bad S hPref]

#print axioms cdxUltra25B_caseBImage
#print axioms cdxUltra25B_localized_caseBImage_finite
#print axioms cdxUltra25B_localized_BBPointSet_finite
#print axioms cdxUltra25B_localized_caseBImage_card
#print axioms cdxUltra25B_localized_caseB_minimal
#print axioms cdxUltra25B_exists_simultaneous_compact_optimum
end Poincare4DModern.Core
