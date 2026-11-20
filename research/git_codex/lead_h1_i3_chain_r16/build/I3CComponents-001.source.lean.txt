import I3CReduction
import H1I2NetComponents
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2 I3StrictLower
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private theorem disk_two_sphere_pathConnected : IsPathConnected (sphere (0 : Disk 2) 1) := by
  apply isPathConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank]
  simp

theorem interior_two_core_data {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach) (hk : S.k = 2) (hp : S.placement = .interior) :
    IsCompact S.disk ∧ IsPathConnected S.disk ∧ IsPathConnected (S.disk ∩ X) ∧
      S.disk ⊆ interiorStratum U := by
  have hD : S.disk = S.core '' closedBall (0 : Disk S.k) 1 := by
    simp [HandleSiteR2.disk, hp, coreDom]
  have hMeet : S.disk ∩ X = S.core '' sphere (0 : Disk S.k) 1 := by
    ext w
    constructor
    · rintro ⟨hw, hX⟩
      obtain ⟨x, hx, rfl⟩ := (show w ∈ S.core '' closedBall (0 : Disk S.k) 1 from hD ▸ hw)
      by_cases hb : x ∈ sphere (0 : Disk S.k) 1
      · exact ⟨x, hb, rfl⟩
      · have hside := S.side (show S.core x ∈ S.core '' (coreDom S.placement S.k \
            attachArc S.placement S.k) from ⟨x, by simp only [hp, coreDom, attachArc]; exact ⟨hx, hb⟩, rfl⟩)
        exact False.elim (hside hX)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hD.symm ▸ (show S.core x ∈ S.core '' closedBall (0 : Disk S.k) 1 from
        ⟨x, sphere_subset_closedBall hx, rfl⟩), (neat_isClosed N).frontier_subset ?_⟩
      apply S.attaching
      exact ⟨x, by simpa [hp, attachArc] using hx, rfl⟩
  have hC : IsPathConnected (closedBall (0 : Disk S.k) 1) :=
    (convex_closedBall _ _).isPathConnected ⟨0, by simp⟩
  have hSp : IsPathConnected (sphere (0 : Disk S.k) 1) := hk.symm ▸ disk_two_sphere_pathConnected
  have hStr := S.in_stratum
  rw [hp] at hStr
  refine ⟨hD.symm ▸ (isCompact_closedBall _ _).image S.smooth.continuous, ?_, ?_, ?_⟩
  · rw [hD]
    exact hC.image' S.smooth.continuous.continuousOn
  · rw [hMeet]
    exact hSp.image' S.smooth.continuous.continuousOn
  · rw [hD]
    exact hStr

private theorem clopen_contains_joined {Z : Type} [TopologicalSpace Z] {K : Set Z}
    (hK : IsClopen K) {a b : Z} (h : Joined a b) (ha : a ∈ K) : b ∈ K := by
  obtain ⟨p⟩ := h
  have hP : IsClopen (p ⁻¹' K) := hK.preimage p.continuous
  have hAll := hP.eq_univ ⟨(0 : unitInterval), by simpa using ha⟩
  have hb : (1 : unitInterval) ∈ p ⁻¹' K := hAll.symm ▸ mem_univ _
  change p 1 ∈ K at hb
  simpa using hb

private theorem disk_unions_cannot_merge {X : Set (W U)} (N : NeatFrontier U X)
    {j : ℕ} (S : Fin j → HandleSiteR2 X N .attach)
    (hD : Pairwise (fun i i' => Disjoint (S i).disk (S i').disk))
    (hc : ∀ i, IsCompact (S i).disk)
    (hAtt : ∀ i, IsPathConnected ((S i).disk ∩ X))
    (a b : X) (h : Joined (inc X (coreUnion S) subset_union_left a)
      (inc X (coreUnion S) subset_union_left b)) : Joined a b := by
  classical
  let := neat_locallyPathConnected N
  let K : Set X := pathComponent a
  have hK : IsClopen K := IsClopen.pathComponent _
  let tag (i : Fin j) : Prop := ∃ w : X, w.val ∈ (S i).disk ∧ w ∈ K
  let A := (Subtype.val : X → W U) '' K ∪ ⋃ i, if tag i then (S i).disk else ∅
  let B := (Subtype.val : X → W U) '' Kᶜ ∪ ⋃ i, if tag i then ∅ else (S i).disk
  have hdisc (i : Fin j) (hi : tag i) (w : X) (hw : w.val ∈ (S i).disk) : w ∈ K := by
    obtain ⟨v, hv, hvK⟩ := hi
    have hpath := (hAtt i).joinedIn v.val ⟨hv, v.property⟩ w.val ⟨hw, w.property⟩
    exact clopen_contains_joined hK (hpath.mono inter_subset_right).joined_subtype hvK
  have hA : IsClosed A := by
    apply ((neat_isClosed N).isClosedMap_subtype_val _ hK.1).union
    apply isClosed_iUnion_of_finite
    intro i
    split_ifs <;> first | exact (hc i).isClosed | exact isClosed_empty
  have hB : IsClosed B := by
    apply ((neat_isClosed N).isClosedMap_subtype_val _ hK.2.isClosed_compl).union
    apply isClosed_iUnion_of_finite
    intro i
    split_ifs <;> first | exact (hc i).isClosed | exact isClosed_empty
  have hcover : coreUnion S ⊆ A ∪ B := by
    rintro w (hw | hw)
    · by_cases hW : (⟨w, hw⟩ : X) ∈ K
      · exact Or.inl (Or.inl ⟨⟨w, hw⟩, hW, rfl⟩)
      · exact Or.inr (Or.inl ⟨⟨w, hw⟩, hW, rfl⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      by_cases ht : tag i
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, by simpa [ht] using hi⟩))
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i, by simpa [ht] using hi⟩))
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    intro w hwa hwb
    rcases hwa with ⟨a₀, ha₀, rfl⟩ | ha
    · rcases hwb with ⟨b₀, hb₀, hep⟩ | hb
      · exact hb₀ (Subtype.ext hep ▸ ha₀)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hb
        split_ifs at hi with ht
        · exact hi
        · exact ht ⟨a₀, hi, ha₀⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ha
      split_ifs at hi with ht
      · rcases hwb with ⟨b₀, hb₀, rfl⟩ | hb
        · exact hb₀ (hdisc i ht b₀ hi)
        · obtain ⟨l, hl⟩ := mem_iUnion.mp hb
          split_ifs at hl with ht'
          · exact hl
          · have hne : i ≠ l := fun e => ht' (e ▸ ht)
            exact Set.disjoint_left.mp (hD hne) hi hl
      · exact hi
  have hCl : IsClopen (Subtype.val ⁻¹' A : Set (coreUnion S)) := by
    refine ⟨hA.preimage continuous_subtype_val, ?_⟩
    have hEq : (Subtype.val ⁻¹' A : Set (coreUnion S))ᶜ = Subtype.val ⁻¹' B := by
      ext w
      exact ⟨fun hn => (hcover w.property).resolve_left hn,
        fun hw ha => Set.disjoint_left.mp hdis ha hw⟩
    rw [← isClosed_compl_iff, hEq]
    exact hB.preimage continuous_subtype_val
  have hMem : b.val ∈ A := clopen_contains_joined hCl h
    (show a.val ∈ A from Or.inl ⟨a, Joined.refl a, rfl⟩)
  rcases hMem with ⟨b₀, hb₀, he⟩ | hB'
  · exact Subtype.ext he ▸ hb₀
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hB'
    split_ifs at hi with ht
    · exact hdisc i ht b hi
    · exact False.elim hi

theorem interior_two_preserves_invUpTo_two {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    (n : ℕ) (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U))
    (hD : Pairwise (fun i i' => Disjoint (S i).disk (S i').disk))
    (hS : ∀ i, (S i).k = 2 ∧ (S i).placement = .interior)
    (Res : HandleResultR2 X N .attach S O) (hInv : InvUpTo 2 n X) :
    InvUpTo 2 n Res.tail := by
  have hGeo (i : Fin j) := interior_two_core_data (S i) (hS i).1 (hS i).2
  have hXC : X ⊆ coreUnion S := subset_union_left
  have hReach (w : coreUnion S) : ∃ x : X, JoinedIn (coreUnion S) w.val x.val := by
    rcases w.property with hx | hd
    · exact ⟨⟨w.val, hx⟩, ⟨Path.refl w.val, fun _ => w.property⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hd
      obtain ⟨a, ha⟩ := (hGeo i).2.2.1.nonempty
      exact ⟨⟨a, ha.2⟩, ((hGeo i).2.1.joinedIn _ hi _ ha.1).mono
        (fun _ h => Or.inr (mem_iUnion.mpr ⟨i, h⟩))⟩
  have hSide (s : Side) (w : coreUnion S) (hw : w.val ∈ sideSet U s) : w.val ∈ X := by
    rcases w.property with hx | hd
    · exact hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hd
    exact (Set.disjoint_left.mp (interiorStratum_disjoint_side s) ((hGeo i).2.2.2 hi) hw).elim
  have hEnd (s : Side) (h : EndComponents (sideSet U s) X) :
      EndComponents (sideSet U s) (coreUnion S) := by
    constructor
    · intro w
      obtain ⟨x, hwx⟩ := hReach w
      obtain ⟨z, hzx⟩ := h.1 x
      exact ⟨⟨inc X (coreUnion S) hXC z.val, z.property⟩,
        (hzx.map (inc X (coreUnion S) hXC).continuous).trans hwx.joined_subtype.symm⟩
    · intro a b hJoined
      let a₀ : {w : X | w.val ∈ sideSet U s} :=
        ⟨⟨a.val.val, hSide s a.val a.property⟩, a.property⟩
      let b₀ : {w : X | w.val ∈ sideSet U s} :=
        ⟨⟨b.val.val, hSide s b.val b.property⟩, b.property⟩
      have h₀ : Joined a₀.val b₀.val := disk_unions_cannot_merge N S hD
        (fun i => (hGeo i).1) (fun i => (hGeo i).2.2.1) a₀.val b₀.val hJoined
      let f (x : {w : X | w.val ∈ sideSet U s}) :
          {w : coreUnion S | w.val ∈ sideSet U s} := ⟨inc X (coreUnion S) hXC x.val, x.property⟩
      have hf : Continuous f := ((inc X (coreUnion S) hXC).continuous.comp
        continuous_subtype_val).subtype_mk _
      exact (h.2 a₀ b₀ h₀).map hf
  have h12 := (invUpTo_two_iff n X).mp hInv
  apply invUpTo_two_core_to_tail n S O Res
  apply (invUpTo_two_iff n (coreUnion S)).mpr
  exact ⟨inv1_of_closed_reachable_subset (neat_isClosed N) hXC h12.1 hReach,
    hEnd .bottom h12.2.1, hEnd .top h12.2.2⟩

end Poincare4D.H1.Handle.I3C
