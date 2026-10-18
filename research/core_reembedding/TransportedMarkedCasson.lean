import ChartImmersionMove
import MarkedFingerBounds
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! The constructed marked Casson family transported to an arbitrary manifold
source and target. The output is a whole-source smooth regular homotopy and
actual clearing of the chosen auxiliary disk interior. Required chart matching,
whole trace containment, and unchanged-source intersection exclusion are stated
explicitly. Their derivation along arbitrary clean exit arcs is not assumed to
follow merely from a normal frame. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.TransportedMarkedCasson
open Set Filter Metric Topology KinkyPlumbing
open scoped ContDiff Manifold

def time (t : ℝ) : ℝ := MarkedFinger.maximum * Real.smoothTransition t
def family (t : ℝ) (z : ℂ) : ℂ × ℂ := MarkedFingerBounds.normalized (time t) z
def normalDisk (p : MarkedAuxiliaryDisk.Disk) : ℂ × ℂ :=
  (ConnectedFingerStart.neighborhood RelativeConnectedFinger.a_pos).symm
    (MarkedAuxiliaryDisk.diskMap p)

theorem family_smooth : ContDiff ℝ ∞ (fun q : ℝ × ℂ => family q.1 q.2) := by
  apply (ConnectedFingerStart.contDiff_straightening RelativeConnectedFinger.a_pos).comp
  exact MarkedFinger.contDiff_joint.comp
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).prodMk contDiff_snd)

theorem family_immersion (t : ℝ) (z : ℂ) :
    IsDiffImmersionAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ × ℂ) (family t) z := by
  have h := (MarkedFinger.isImmersionAt_map (time t) z).isDiffImmersionAt (by simp)
  exact h.comp_isLocalDiffeomorphAt_right
    ((ConnectedFingerStart.smoothNeighborhood RelativeConnectedFinger.a_pos).symm.isLocalDiffeomorph _)
    (by simp)

theorem family_initial (z : ℂ) : family 0 z = (z,0) := by
  unfold family time
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num),mul_zero]
  exact MarkedFingerBounds.normalized_initial z

theorem family_fixed (t : ℝ) {z : ℂ} (hz : z ∉ tsupport MarkedFinger.weight) :
    family t z = (z,0) :=
  MarkedFingerBounds.normalized_fixed _ (image_eq_zero_of_notMem_tsupport hz)

theorem support_compact : IsCompact (tsupport MarkedFinger.weight) := by
  apply (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have h := MarkedFingerBounds.active_source_bounds hz
  apply mem_closedBall_zero_iff.mpr
  have hb := Complex.norm_le_abs_re_add_abs_im z
  have hre : |z.re| < 17/16 := abs_lt.mpr ⟨by linarith [h.1],h.2.1⟩
  linarith [h.2.2]

theorem family_final_disk (z : ℂ) (p : MarkedAuxiliaryDisk.Disk) :
    family 1 z = normalDisk p ↔
      z = ConnectedFinger.negativeSource (MarkedAuxiliaryDisk.b + p.1) ∧ (p.2 : ℝ) = 0 := by
  unfold family time MarkedFingerBounds.normalized normalDisk
  rw [Real.smoothTransition.one_of_one_le (by norm_num),mul_one,
    (ConnectedFingerStart.neighborhood RelativeConnectedFinger.a_pos).symm.injective.eq_iff]
  exact MarkedDiskIntersection.final_whole_intersection_iff z p

theorem family_final_fibers (z v : ℂ) : family 1 z = family 1 v ↔
    z = v ∨ (z.im = v.im ∧ (z.im = MarkedFinger.root ∨ z.im = -MarkedFinger.root) ∧
      ((z.re = 1 ∧ v.re = -1) ∨ (z.re = -1 ∧ v.re = 1))) := by
  unfold family time MarkedFingerBounds.normalized
  rw [Real.smoothTransition.one_of_one_le (by norm_num),mul_one,
    (ConnectedFingerStart.neighborhood RelativeConnectedFinger.a_pos).symm.injective.eq_iff]
  exact MarkedFinger.final_fibers z v

/-- Uniform compact source support preserves properness; this also applies to
the whole homotopy when its time parameter is compact. -/
theorem proper_of_fixed_off_compact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactlyCoherentSpace Y]
    {f g : X → Y} (hf : IsProperMap f) (hg : Continuous g)
    {K : Set X} (hK : IsCompact K) (hfix : ∀ x, x ∉ K → g x = f x) :
    IsProperMap g := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hg,fun L hL => ?_⟩
  apply (hK.union (hf.isCompact_preimage hL)).of_isClosed_subset (hL.isClosed.preimage hg)
  intro x hx
  by_cases hxK : x ∈ K
  · exact Or.inl hxK
  · exact Or.inr (by simpa only [mem_preimage,hfix x hxK] using hx)

variable {H H' N M : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace N] [T2Space N] [ChartedSpace H N]
  [TopologicalSpace M] [ChartedSpace H' M]
  {I : ModelWithCorners ℝ ℂ H} {J : ModelWithCorners ℝ (ℂ × ℂ) H'}

/-- The actual transported auxiliary disk, including its boundary. -/
def diskMap (c : PartialDiffeomorph J 𝓘(ℝ,ℂ × ℂ) M (ℂ × ℂ) ∞)
    (hdisk : ∀ p, normalDisk p ∈ c.target) : C(MarkedAuxiliaryDisk.Disk,M) where
  toFun p := c.symm (normalDisk p)
  continuous_toFun := c.symm.contMDiffOn.continuousOn.comp_continuous
    ((ConnectedFingerStart.neighborhood RelativeConnectedFinger.a_pos).symm.continuous.comp
      MarkedAuxiliaryDisk.diskMap.continuous) hdisk

theorem isClosedEmbedding_diskMap [T2Space M]
    (c : PartialDiffeomorph J 𝓘(ℝ,ℂ × ℂ) M (ℂ × ℂ) ∞)
    (hdisk : ∀ p, normalDisk p ∈ c.target) : IsClosedEmbedding (diskMap c hdisk) := by
  apply (diskMap c hdisk).continuous.isClosedEmbedding
  intro p q he
  have h := c.symm.toOpenPartialHomeomorph.injOn (hdisk p) (hdisk q) he
  exact MarkedAuxiliaryDisk.isClosedEmbedding_diskMap.injective
    ((ConnectedFingerStart.neighborhood RelativeConnectedFinger.a_pos).symm.injective h)

/-- The local model is genuinely consumed on an arbitrary whole source.
The chosen disk may retain its fixed edge; every other point is cleared.
No smooth family or regular-homotopy conclusion is supplied as an input. -/
theorem exists_whole_clearing_move
    (a : PartialDiffeomorph I 𝓘(ℝ,ℂ) N ℂ ∞)
    (c : PartialDiffeomorph J 𝓘(ℝ,ℂ × ℂ) M (ℂ × ℂ) ∞)
    (f : N → M) (hf : ContMDiff I J ∞ f) (himm : ∀ x, IsDiffImmersionAt I J f x)
    (hsupport : tsupport MarkedFinger.weight ⊆ a.target)
    (hfc : MapsTo f a.source c.source)
    (hmatch : ∀ x ∈ a.source, c (f x) = (a x,0))
    (htrace : ∀ t x, x ∈ a.source → family t (a x) ∈ c.target)
    (hdisk : ∀ p, normalDisk p ∈ c.target)
    (houtside : ∀ x, x ∉ a.source → ∀ p : MarkedAuxiliaryDisk.Disk,
      f x = c.symm (normalDisk p) → (p.2 : ℝ) = 0) :
    ∃ K : Set N, IsCompact K ∧ K ⊆ a.source ∧ ∃ G : ℝ → N → M,
      ContMDiff (𝓘(ℝ,ℝ).prod I) J ∞ (fun q : ℝ × N => G q.1 q.2) ∧
      (∀ t x, IsDiffImmersionAt I J (G t) x) ∧
      (∀ x, G 0 x = f x) ∧
      (∀ t x, x ∉ K → G t x = f x) ∧
      (∀ t x, x ∈ a.source → G t x = c.symm (family t (a x))) ∧
      ∀ x (p : MarkedAuxiliaryDisk.Disk),
        G 1 x = c.symm (normalDisk p) → (p.2 : ℝ) = 0 := by
  let K : Set N := a.symm '' tsupport MarkedFinger.weight
  have hK : IsCompact K := support_compact.image_of_continuousOn
    (a.symm.contMDiffOn.continuousOn.mono hsupport)
  have hKa : K ⊆ a.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact a.map_target (hsupport hz)
  have hfix (t : ℝ) (x : N) (hx : x ∈ a.source) (hxK : x ∉ K) :
      family t (a x) = c (f x) := by
    rw [hmatch x hx]
    apply family_fixed
    intro hz
    exact hxK ⟨a x,hz,a.left_inv hx⟩
  obtain ⟨G,hG,hGi,hGzero,hGfix,hGlocal⟩ :=
    ChartImmersionMove.exists_whole_immersion_family a c f hf himm family family_smooth
      (fun t z _ => family_immersion t z) hK.isClosed hKa hfc htrace
      (fun x hx => (family_initial (a x)).trans (hmatch x hx).symm) hfix
  refine ⟨K,hK,hKa,G,hG,hGi,hGzero,hGfix,hGlocal,?_⟩
  intro x p he
  by_cases hx : x ∈ a.source
  · rw [hGlocal 1 x hx] at he
    have he' : family 1 (a x) = normalDisk p :=
      c.symm.toOpenPartialHomeomorph.injOn (htrace 1 x hx) (hdisk p) he
    exact ((family_final_disk (a x) p).mp he').2
  · have hxK : x ∉ K := fun hk => hx (hKa hk)
    rw [hGfix 1 x hxK] at he
    exact houtside x hx p he

def newPair (a : PartialDiffeomorph I 𝓘(ℝ,ℂ) N ℂ ∞) (x y : N) : Prop :=
  x ∈ a.source ∧ y ∈ a.source ∧
    (a x).im = (a y).im ∧ ((a x).im = MarkedFinger.root ∨ (a x).im = -MarkedFinger.root) ∧
    (((a x).re = 1 ∧ (a y).re = -1) ∨ ((a x).re = -1 ∧ (a y).re = 1))

omit [T2Space N] in
/-- Whole fibers, including every old source point outside the moving chart.
The clean initial chart condition excludes extra remote intersections. -/
theorem whole_final_fibers
    (a : PartialDiffeomorph I 𝓘(ℝ,ℂ) N ℂ ∞)
    (c : PartialDiffeomorph J 𝓘(ℝ,ℂ × ℂ) M (ℂ × ℂ) ∞)
    (f : N → M) (hfc : MapsTo f a.source c.source)
    (hclean : f ⁻¹' c.source ⊆ a.source)
    (hmatch : ∀ x ∈ a.source, c (f x) = (a x,0))
    (htrace : ∀ x ∈ a.source, family 1 (a x) ∈ c.target)
    (g : N → M) (hlocal : ∀ x ∈ a.source, g x = c.symm (family 1 (a x)))
    (houtside : ∀ x, x ∉ a.source → g x = f x) (x y : N) :
    g x = g y ↔ f x = f y ∨ newPair a x y := by
  have old_injective {u v : N} (hu : u ∈ a.source) (hv : v ∈ a.source)
      (he : f u = f v) : u = v := by
    have hc := congrArg c he
    rw [hmatch u hu,hmatch v hv] at hc
    exact a.toOpenPartialHomeomorph.injOn hu hv (congrArg Prod.fst hc)
  by_cases hx : x ∈ a.source <;> by_cases hy : y ∈ a.source
  · have hcancel : c.symm (family 1 (a x)) = c.symm (family 1 (a y)) ↔
        family 1 (a x) = family 1 (a y) :=
      ⟨fun h => c.symm.toOpenPartialHomeomorph.injOn (htrace x hx) (htrace y hy) h,
        congrArg c.symm⟩
    rw [hlocal x hx,hlocal y hy,hcancel,family_final_fibers]
    constructor
    · rintro (he|he)
      · exact Or.inl (congrArg f (a.toOpenPartialHomeomorph.injOn hx hy he))
      · exact Or.inr ⟨hx,hy,he⟩
    · rintro (he|he)
      · exact Or.inl (congrArg a (old_injective hx hy he))
      · exact Or.inr he.2.2
  · have hne : g x ≠ g y := by
      intro he
      have hm : g x ∈ c.source := by rw [hlocal x hx]; exact c.map_target (htrace x hx)
      rw [he,houtside y hy] at hm
      exact hy (hclean hm)
    refine iff_of_false hne ?_
    rintro (he|he)
    · apply hy
      apply hclean
      change f y ∈ c.source
      rw [← he]
      exact hfc hx
    · exact hy he.2.1
  · have hne : g x ≠ g y := by
      intro he
      have hm : g y ∈ c.source := by rw [hlocal y hy]; exact c.map_target (htrace y hy)
      rw [← he,houtside x hx] at hm
      exact hx (hclean hm)
    refine iff_of_false hne ?_
    rintro (he|he)
    · apply hx
      apply hclean
      change f x ∈ c.source
      rw [he]
      exact hfc hy
    · exact hx he.1
  · rw [houtside x hx,houtside y hy]
    exact or_iff_left (fun h => hx h.1) |>.symm

/-- A whole regular clearing move with a complete final fiber classification.
The source chart may have two components, one moving and one stationary; its
target need only contain the actual compact positive-sheet support. -/
theorem exists_whole_clearing_move_with_fibers
    [T2Space M] [CompactlyCoherentSpace M]
    (a : PartialDiffeomorph I 𝓘(ℝ,ℂ) N ℂ ∞)
    (c : PartialDiffeomorph J 𝓘(ℝ,ℂ × ℂ) M (ℂ × ℂ) ∞)
    (f : N → M) (hf : ContMDiff I J ∞ f) (himm : ∀ x, IsDiffImmersionAt I J f x)
    (hproper : IsProperMap f)
    (hsupport : tsupport MarkedFinger.weight ⊆ a.target)
    (hfc : MapsTo f a.source c.source) (hclean : f ⁻¹' c.source ⊆ a.source)
    (hmatch : ∀ x ∈ a.source, c (f x) = (a x,0))
    (htrace : ∀ t x, x ∈ a.source → family t (a x) ∈ c.target)
    (hdisk : ∀ p, normalDisk p ∈ c.target) :
    ∃ K : Set N, IsCompact K ∧ K ⊆ a.source ∧ ∃ G : ℝ → N → M,
      ContMDiff (𝓘(ℝ,ℝ).prod I) J ∞ (fun q : ℝ × N => G q.1 q.2) ∧
      (∀ t x, IsDiffImmersionAt I J (G t) x) ∧
      (∀ x, G 0 x = f x) ∧
      (∀ t x, x ∉ K → G t x = f x) ∧
      (∀ t x, x ∈ a.source → G t x = c.symm (family t (a x))) ∧
      (∀ x (p : MarkedAuxiliaryDisk.Disk), G 1 x = c.symm (normalDisk p) → (p.2 : ℝ) = 0) ∧
      (∀ x y, G 1 x = G 1 y ↔ f x = f y ∨ newPair a x y) ∧
      (∀ t, IsProperMap (G t)) ∧
      IsProperMap (fun q : unitInterval × N => G (q.1 : ℝ) q.2) := by
  obtain ⟨K,hK,hKa,G,hG,hGi,hGzero,hGfix,hGlocal,hclear⟩ :=
    exists_whole_clearing_move a c f hf himm hsupport hfc hmatch htrace hdisk (by
      intro x hx p he
      exfalso
      apply hx
      apply hclean
      change f x ∈ c.source
      rw [he]
      exact c.map_target (hdisk p))
  refine ⟨K,hK,hKa,G,hG,hGi,hGzero,hGfix,hGlocal,hclear,?_,?_,?_⟩
  · exact whole_final_fibers a c f hfc hclean hmatch (htrace 1) (G 1) (hGlocal 1)
      (fun x hx => hGfix 1 x (fun hk => hx (hKa hk)))
  · intro t
    exact proper_of_fixed_off_compact hproper
      (hG.continuous.comp (continuous_const.prodMk continuous_id)) hK (hGfix t)
  · apply proper_of_fixed_off_compact (hproper.comp isProperMap_snd_of_compactSpace)
      (hG.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (isCompact_univ.prod hK)
    intro q hq
    exact hGfix _ _ (fun hx => hq ⟨mem_univ _,hx⟩)

end Poincare4D.CoreReembedding.TransportedMarkedCasson
