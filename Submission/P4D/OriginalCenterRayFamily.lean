import Submission.P4D.Port436
import Submission.P4D.AmbientRadial
import Submission.P4D.GenericPuncturedRayFamily
import Submission.P4D.RegularRayHomeomorphTransport
import Submission.P4D.PunctureClosedMargin

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual regular-ray and anchored families at the ORIGINAL centers.
DeepSeek's ambient radialization and arbitrary-index corridor producer are
composed, and the inverse of the produced ambient homeomorphism restores every
original center before transport through the original punctured chart.
No ambient homeomorphism, separated directions, finite-superlevel condition,
regular-ray chart, or flat-chart family is a supplied terminal input.
Prescribed whole closed holes and the final Lashof/S2 consumer remain separate. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open LashofTubeAssembly LashofTubeAssembly.AnchoredFlatChartFamily

namespace OriginalCenterRayFamily
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev P0 := ({0}ᶜ : Set E4)
variable {ι : Type*} [Countable ι]

/-- Arbitrary original bounded locally finite centers produce actual proper
regular-ray charts, with disjoint locally finite WHOLE chart domains. -/
theorem exists_original_regular_family (R : ℝ) (hR : 0 < R)
    (q : ι → P0) (hinj : Function.Injective q)
    (hLF : LocallyFinite (fun i => ({q i} : Set P0)))
    (hbound : ∀ i, ‖(q i : E4)‖ < R) :
    ∃ r : ι → RegularRayChart P0 3,
      (∀ i, (r i).center = q i) ∧
      (∀ i x, ‖((r i).F x : E4)‖ ≤ 3 * R) ∧
      (∀ i j, i ≠ j → Disjoint (r i).chartDomain (r j).chartDomain) ∧
      LocallyFinite (fun i => (r i).chartDomain) := by
  obtain ⟨H, hfix, hinside, hrays, hfinite⟩ :=
    DSTubeModel.exists_ambient_radialization_gen R hR q hinj hLF hbound
  have hsep : ∀ i j, i ≠ j → ∀ a : ℝ, 0 < a →
      (H (q i) : E4) ≠ a • (H (q j) : E4) := by
    intro i j hij a ha he
    exact Set.disjoint_left.mp (hrays i j hij)
      ⟨1, one_pos, by simp⟩ ⟨a, ha, he⟩
  obtain ⟨r, hcenter, hfull, hdisj, hlocal⟩ :=
    GenericPuncturedRayFamily.exists_regular_ray_family
      (fun i => H (q i)) hfinite hsep
  have hfull' : ∀ i x, ‖((r i).F x : E4)‖ ≤ 3 * R := by
    intro i x
    have hx := hfull i (mem_range_self x)
    change ‖((r i).F x : E4)‖ < 3 * ‖(H (q i) : E4)‖ at hx
    have hi := hinside i
    linarith
  refine ⟨fun i => (r i).mapHomeomorph H.symm, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (r i).mapHomeomorph_symm_center_of_eq H (q i) (hcenter i)
  · exact RegularRayHomeomorphTransport.mapHomeomorph_symm_full_bound
      r H (by linarith : R ≤ 3 * R) hfix hfull'
  · exact RegularRayChart.disjoint_mapHomeomorph_chartDomain r H.symm hdisj
  · exact RegularRayChart.locallyFinite_mapHomeomorph_chartDomain r H.symm hlocal

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- The same original chart u transfers the actual whole family into its puncture.
The full-range bound, not only the closed-half-space bound, supplies local
finiteness across the boundary of the original open chart. -/
theorem exists_original_chart_regular_family
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ) (hR : 0 < R)
    (q : ι → P0) (hinj : Function.Injective q)
    (hLF : LocallyFinite (fun i => ({q i} : Set P0)))
    (hbound : ∀ i, ‖(q i : E4)‖ < R) :
    ∃ r : ι → RegularRayChart ({u 0}ᶜ : Set M) 3,
      (∀ i, (r i).center = PunctureClosedMargin.punctureMap u hu (q i)) ∧
      (∀ i j, i ≠ j → Disjoint (r i).chartDomain (r j).chartDomain) ∧
      LocallyFinite (fun i => (r i).chartDomain) := by
  obtain ⟨r, hc, hb, hd, hl⟩ := exists_original_regular_family R hR q hinj hLF hbound
  let s := fun i => PunctureClosedMargin.transportRegularRayChart u hu (3 * R)
    (r i) (fun x => hb i x.1)
  have he : ∀ i, (s i).chartDomain =
      PunctureClosedMargin.punctureMap u hu '' (r i).chartDomain := by
    intro i
    change range (PunctureClosedMargin.punctureMap u hu ∘ (r i).F) =
      PunctureClosedMargin.punctureMap u hu '' range (r i).F
    exact Set.range_comp _ _
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i
    change PunctureClosedMargin.punctureMap u hu (r i).center = _
    rw [hc i]
  · intro i j hij
    rw [he i, he j, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact Set.disjoint_left.mp (hd i j hij) hx
      ((PunctureClosedMargin.isOpenEmbedding_punctureMap u hu).injective hyx ▸ hy)
  · have h := PunctureClosedMargin.locallyFinite_transfer u hu (3 * R)
      (fun i => (r i).chartDomain) hl (by
        rintro i x ⟨z, rfl⟩
        exact hb i z)
    simpa only [he] using h

/-- Literal anchored-family consumer, with precisely the original prescribed
centers u(q_i), and pairwise disjoint locally finite complete ambient domains. -/
theorem exists_original_anchored_family
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ) (hR : 0 < R)
    (q : ι → P0) (hinj : Function.Injective q)
    (hLF : LocallyFinite (fun i => ({q i} : Set P0)))
    (hbound : ∀ i, ‖(q i : E4)‖ < R) :
    ∃ A : AnchoredFlatChartFamily ({u 0}ᶜ : Set M) 3 ι,
      (∀ i, A.p i = PunctureClosedMargin.punctureMap u hu (q i)) ∧
      (∀ i j, i ≠ j → Disjoint (A.U i) (A.U j)) ∧ LocallyFinite A.U := by
  obtain ⟨r, hc, hd, hl⟩ :=
    exists_original_chart_regular_family u hu R hR q hinj hLF hbound
  let F : RayTubeChartFamily ({u 0}ᶜ : Set M) 3 ι :=
    { chart := fun i => (r i).toRayTubeChart
      hdisj := fun i j hij => (hd i j hij).mono
        (r i).tube_subset_chartDomain (r j).tube_subset_chartDomain
      hlf := hl.subset (fun i => (r i).tube_subset_chartDomain) }
  exact ⟨F.toAnchoredFlatChartFamily hl, hc, hd, hl⟩

/-- An actually infinite collinear input family exercises radialization rather
than assuming the input centers already have disjoint positive rays. -/
theorem infinite_original_centers_calibration :
    ∃ A : AnchoredFlatChartFamily P0 3 ℕ,
      (∀ n, A.p n = DSTubeModel.qInf n) ∧
      (∀ m n, m ≠ n → Disjoint (A.U m) (A.U n)) ∧ LocallyFinite A.U := by
  have h := exists_original_anchored_family (id : E4 → E4) IsOpenEmbedding.id
    DSTubeModel.bound DSTubeModel.bound_pos DSTubeModel.qInf DSTubeModel.qInf_inj
    DSTubeModel.qInf_locallyFinite DSTubeModel.qInf_bound
  exact h

end OriginalCenterRayFamily
