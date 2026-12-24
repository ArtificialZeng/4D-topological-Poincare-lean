import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.SubordinateMaxFunctions
import Mathlib.Data.Finset.Sort

noncomputable section

/-! Closed control covers for locally finite compositions. The finite controlling
index sets are produced from local finiteness, rather than assumed as extra data. -/

namespace PunctureSmoothing.MicrobundleHomotopy

open Set Topology

/-- A locally finite family admits a locally finite closed cover with finitely many
controlling indices on each piece. Every member meeting a piece is controlled.
The original family does not itself need to consist of closed sets. -/
theorem exists_locallyFinite_control_cover
    {ι : Type*} {A : Type*} [TopologicalSpace A] [T2Space A] [ParacompactSpace A]
    (K : ι → Set A) (hfin : LocallyFinite K) :
    ∃ (C : A → Set A) (F : A → Finset ι),
      (∀ a, IsClosed (C a)) ∧ LocallyFinite C ∧ (⋃ a, C a = univ) ∧
      ∀ a i, (K i ∩ C a).Nonempty → i ∈ F a := by
  classical
  have hlocal (a : A) : ∃ V : Set A, IsOpen V ∧ a ∈ V ∧
      {i | (K i ∩ V).Nonempty}.Finite := by
    obtain ⟨V, haV, hVfin⟩ := hfin a
    obtain ⟨W, hWV, hWo, haW⟩ := mem_nhds_iff.mp haV
    refine ⟨W, hWo, haW, hVfin.subset ?_⟩
    rintro i ⟨x, hxi, hxW⟩
    exact ⟨x, hxi, hWV hxW⟩
  choose V hVo haV hVfin using hlocal
  have hVcover : ⋃ a, V a = univ :=
    iUnion_eq_univ_iff.mpr fun a ↦ ⟨a, haV a⟩
  obtain ⟨_lam, C, hCc, hCf, hCcover, hCV, _hCone, _hSupp, _hSub, _hNear⟩ :=
    exists_subordinate_max_functions V hVo hVcover
  refine ⟨C, fun a ↦ (hVfin a).toFinset, hCc, hCf, hCcover, ?_⟩
  intro a i hi
  apply ((hVfin a).mem_toFinset).mpr
  obtain ⟨x, hxi, hxC⟩ := hi
  exact ⟨x, hxi, hCV a hxC⟩

/-- Filtering sorted finite sets gives the same word whenever both finite sets
capture every active index. Inactive extra indices have no effect. -/
theorem sorted_active_words_eq
    {ι : Type*} [LinearOrder ι] (p : ι → Prop) [DecidablePred p]
    (F G : Finset ι) (hF : ∀ i, p i → i ∈ F) (hG : ∀ i, p i → i ∈ G) :
    F.sort.filter (fun i ↦ decide (p i)) = G.sort.filter (fun i ↦ decide (p i)) := by
  apply List.Perm.eq_of_pairwise' (r := fun i j : ι ↦ i ≤ j)
  · exact (F.pairwise_sort (· ≤ ·)).filter _
  · exact (G.pairwise_sort (· ≤ ·)).filter _
  · apply (List.perm_ext_iff_of_nodup
      ((F.sort_nodup (· ≤ ·)).filter _) ((G.sort_nodup (· ≤ ·)).filter _)).mpr
    intro i
    simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact ⟨fun hi ↦ ⟨hG i hi.2, hi.2⟩, fun hi ↦ ⟨hF i hi.2, hi.2⟩⟩

open scoped Classical in
/-- The actual active words for two overlapping control pieces agree, in the same
fixed index order. The hypothesis is the concrete control condition produced above. -/
theorem control_cover_active_words_eq
    {ι : Type*} {A : Type*} {J : Type*} [LinearOrder ι]
    (K : ι → Set A) (C : J → Set A) (F : J → Finset ι)
    (hcontrol : ∀ j i, (K i ∩ C j).Nonempty → i ∈ F j)
    {j k : J} {a : A} (haj : a ∈ C j) (hak : a ∈ C k) :
    (F j).sort.filter (fun i ↦ decide (a ∈ K i)) =
      (F k).sort.filter (fun i ↦ decide (a ∈ K i)) := by
  apply sorted_active_words_eq (fun i ↦ a ∈ K i)
  · intro i hi
    exact hcontrol j i ⟨a, hi, haj⟩
  · intro i hi
    exact hcontrol k i ⟨a, hi, hak⟩

end PunctureSmoothing.MicrobundleHomotopy
