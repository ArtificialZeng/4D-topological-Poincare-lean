import ClusterLocalRegularity
import UniformClusterRounding
import JointRoundingSupports

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology
open scoped Manifold ContDiff Classical BigOperators
namespace Poincare4D.NativeFiniteCluster
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeCriticalAttachment

variable {ι : Type} [Fintype ι] {m : ℕ} {k : ι→ℕ} {hk : ∀i,k i≤m+1}
  {c a : ℝ} {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel (m+1)) H} {g : X→ℝ}
  (D : ∀i,MorseChart (m+1) (k i) (hk i) c I g) (q : ∀i,RoundingData (D i) a)

/-- The actual finite sum modifies g only on the supplied original rounding regions. -/
def aggregateRounded (ε : ℝ) (x : X) : ℝ :=
  g x+ε+∑i, (roundedFunction (D i) (q i) x-(g x+(q i).ε))

def aggregateComparison (ε : ℝ) (s : ℝ) (x : X) : ℝ :=
  (1-s)*(aggregateRounded D q ε x-c)+s*(g x-c-ε)

theorem aggregateRounded_local (ε : ℝ) {i : ι} (hε : (q i).ε=ε) {x : X}
    (hx : ∀j,j≠i → x∉roundingRegion (D j) (q j)) :
    aggregateRounded D q ε x=roundedFunction (D i) (q i) x := by
  unfold aggregateRounded
  rw [Finset.sum_eq_single i]
  · rw [hε]; ring
  · intro j _ hji
    exact sub_eq_zero.mpr (roundedFunction_outside (D j) (q j) (hx j hji))
  · simp

theorem aggregateComparison_local (ε : ℝ) {i : ι} (hε : (q i).ε=ε) {x : X}
    (hx : ∀j,j≠i → x∉roundingRegion (D j) (q j)) (s : ℝ) :
    aggregateComparison D q ε s x=comparisonFamily (D i) (q i) s x := by
  unfold aggregateComparison comparisonFamily
  rw [aggregateRounded_local D q ε hε hx,hε]

theorem aggregateRounded_outside (ε : ℝ) {x : X}
    (hx : x∉⋃i,roundingRegion (D i) (q i)) : aggregateRounded D q ε x=g x+ε := by
  unfold aggregateRounded
  have hz : ∀i,roundedFunction (D i) (q i) x-(g x+(q i).ε)=0 := fun i =>
    sub_eq_zero.mpr (roundedFunction_outside (D i) (q i)
      (fun hi=>hx (mem_iUnion.mpr ⟨i,hi⟩)))
  simp only [hz,Finset.sum_const_zero,add_zero]

theorem aggregateComparison_outside (ε s : ℝ) {x : X}
    (hx : x∉⋃i,roundingRegion (D i) (q i)) :
    aggregateComparison D q ε s x=g x-c+ε*(1-2*s) := by
  unfold aggregateComparison
  rw [aggregateRounded_outside D q ε hx]
  ring

variable [T2Space X]

theorem aggregateComparison_eventually_local (ε : ℝ) {i : ι} (hε : (q i).ε=ε)
    (hsep : Pairwise fun i j=>Disjoint (roundingRegion (D i) (q i))
      (roundingRegion (D j) (q j))) {x : X} (hx : x∈roundingRegion (D i) (q i)) (s : ℝ) :
    aggregateComparison D q ε s =ᶠ[𝓝 x] comparisonFamily (D i) (q i) s := by
  have hn : ∀j, ∀ᶠ y in 𝓝 x, j≠i → y∉roundingRegion (D j) (q j) := by
    intro j
    by_cases hji : j=i
    · exact Filter.Eventually.of_forall (by simp [hji])
    · have hxj : x∉roundingRegion (D j) (q j) := fun hj =>
        Set.disjoint_left.mp (hsep (Ne.symm hji)) hx hj
      filter_upwards [(isCompact_roundingRegion (D j) (q j)).isClosed.isOpen_compl.mem_nhds hxj] with y hy
      exact fun _=>hy
  filter_upwards [Filter.eventually_all.mpr hn] with y hy
  exact aggregateComparison_local D q ε hε hy s

theorem contMDiff_aggregateRounded (ε : ℝ) (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (aggregateRounded D q ε) := by
  apply (hg.add contMDiff_const).add
  exact contMDiff_finsetSum (fun i _=>
    (contMDiff_roundedFunction (D i) (q i) hg).sub (hg.add contMDiff_const))

theorem contMDiff_aggregateComparison (ε : ℝ) (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun z : X×ℝ=>aggregateComparison D q ε z.2 z.1) := by
  have hr := (contMDiff_aggregateRounded D q ε hg).comp
    (contMDiff_fst (N:=ℝ) (I:=I) (J:=𝓘(ℝ,ℝ)))
  have hg' := hg.comp (contMDiff_fst (N:=ℝ) (I:=I) (J:=𝓘(ℝ,ℝ)))
  have hs := contMDiff_snd (M:=X) (N:=ℝ) (I:=I) (J:=𝓘(ℝ,ℝ)) (n:=∞)
  exact ((contMDiff_const.sub hs).mul (hr.sub contMDiff_const)).add
    (hs.mul ((hg'.sub contMDiff_const).sub contMDiff_const))

/-- The only critical-point premise is exhaustive coverage of the ORIGINAL
band by the actual chart centers. Equal critical values and any finite number
of points are allowed; regularity of the aggregate is the conclusion. -/
theorem aggregateComparison_no_critical (ε τ : ℝ)
    (hε : ∀i,(q i).ε=ε) (hτ : ∀i,τ≤(q i).τ)
    (hεpos : 0≤ε) (hwidth : ε+2*τ≤a)
    (hsep : Pairwise fun i j=>Disjoint (roundingRegion (D i) (q i))
      (roundingRegion (D j) (q j)))
    (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (hcover : ∀x,g x∈Icc (c-a) (c+a) → IsCriticalPointAt I g x → ∃i,x=(D i).p)
    {s : ℝ} (hs : s∈Icc 0 1) {x : X}
    (hx : |aggregateComparison D q ε s x|≤2*τ) :
    ¬IsCriticalPointAt I (aggregateComparison D q ε s) x := by
  by_cases hK : x∈⋃i,roundingRegion (D i) (q i)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hK
    have he := aggregateComparison_eventually_local D q ε (hε i) hsep hi s
    have hv := he.self_of_nhds
    have hs' : |comparisonFamily (D i) (q i) s x|≤2*(q i).τ := by
      rw [←hv]; exact hx.trans (mul_le_mul_of_nonneg_left (hτ i) (by norm_num))
    intro hc
    apply comparison_regular_inside_region (D i) (q i) hs hi hs'
    change mfderiv I 𝓘(ℝ,ℝ) _ x=0 at hc ⊢
    have heq := Filter.EventuallyEq.mfderiv_eq (I:=I) (I':=𝓘(ℝ,ℝ)) he
    rw [heq] at hc
    exact hc
  · have he : aggregateComparison D q ε s =ᶠ[𝓝 x]
        (fun y=>g y-c+ε*(1-2*s)) := by
      have hopen := (isCompact_iUnion (fun i=>isCompact_roundingRegion (D i) (q i))).isClosed.isOpen_compl
      filter_upwards [hopen.mem_nhds hK] with y hy
      exact aggregateComparison_outside D q ε s hy
    have hprod : -ε≤ε*(1-2*s) ∧ ε*(1-2*s)≤ε := by
      constructor <;> nlinarith [hs.1,hs.2]
    have hgx : g x∈Icc (c-a) (c+a) := by
      rw [he.self_of_nhds] at hx
      obtain ⟨hl,hu⟩ := abs_le.mp hx
      constructor <;> linarith [hprod.1,hprod.2]
    intro hc
    have hc' : IsCriticalPointAt I (fun y=>g y-c+ε*(1-2*s)) x := by
      change mfderiv I 𝓘(ℝ,ℝ) _ x=0 at hc ⊢
      have heq := Filter.EventuallyEq.mfderiv_eq (I:=I) (I':=𝓘(ℝ,ℝ)) he
      rw [heq] at hc
      exact hc
    have hgf : IsCriticalPointAt I g x := constant_shift_criticalPoint hg x
      (-c+ε*(1-2*s)) (by simpa only [sub_eq_add_neg,add_assoc] using hc')
    obtain ⟨i,hi⟩ := hcover x hgx hgf
    apply hK
    refine mem_iUnion.mpr ⟨i,0,?_,?_⟩
    · have hp := (q i).R₀_R₁
      have hn := (q i).R₀_nonneg
      simpa [morseNorm] using (show 0≤(q i).R₁ by linarith)
    · exact (D i).map_zero.trans hi.symm

omit [T2Space X] in
/-- At every point one actual chart comparison supplies the aggregate value.
The proof uses disjointness, not a presumed aggregate regularity theorem. -/
theorem aggregateComparison_eq_some [Nonempty ι] (ε : ℝ) (hε : ∀i,(q i).ε=ε)
    (hsep : Pairwise fun i j=>Disjoint (roundingRegion (D i) (q i))
      (roundingRegion (D j) (q j))) (x : X) :
    ∃i,∀s,aggregateComparison D q ε s x=comparisonFamily (D i) (q i) s x := by
  classical
  by_cases hx : x∈⋃i,roundingRegion (D i) (q i)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    refine ⟨i,fun s=>aggregateComparison_local D q ε (hε i) ?_ s⟩
    intro j hji hj
    exact Set.disjoint_left.mp (hsep (Ne.symm hji)) hi hj
  · let i : ι := Classical.choice inferInstance
    exact ⟨i,fun s=>aggregateComparison_local D q ε (hε i)
      (fun j _ hj=>hx (mem_iUnion.mpr ⟨j,hj⟩)) s⟩

/-- Compactness of the entire aggregate strip, including the original regular
region between all charts. -/
theorem isCompact_aggregateComparison_strip [Nonempty ι] (ε τ : ℝ)
    (hε : ∀i,(q i).ε=ε) (hτ : ∀i,τ≤(q i).τ)
    (hsep : Pairwise fun i j=>Disjoint (roundingRegion (D i) (q i))
      (roundingRegion (D j) (q j))) (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (hc : IsCompact (g⁻¹' Icc (c-a) (c+a))) :
    IsCompact {z : X×ℝ | |aggregateComparison D q ε z.2 z.1|≤2*τ ∧ z.2∈Icc 0 1} := by
  apply (isCompact_iUnion (fun i=>isCompact_comparisonFamily_strip (D i) (q i) hg hc)).of_isClosed_subset
  · exact (isClosed_le (contMDiff_aggregateComparison D q ε hg).continuous.abs continuous_const).inter
      (isClosed_Icc.preimage continuous_snd)
  · intro z hz
    change |aggregateComparison D q ε z.2 z.1|≤2*τ ∧ z.2∈Icc 0 1 at hz
    obtain ⟨i,hi⟩ := aggregateComparison_eq_some D q ε hε hsep z.1
    exact mem_iUnion.mpr ⟨i,by rw [hi z.2] at hz; exact
      ⟨hz.1.trans (mul_le_mul_of_nonneg_left (hτ i) (by norm_num)),hz.2⟩⟩

omit [T2Space X] in
theorem aggregateComparison_deep [Nonempty ι] (ε τ : ℝ)
    (hε : ∀i,(q i).ε=ε) (hτ : ∀i,τ≤(q i).τ)
    (hsep : Pairwise fun i j=>Disjoint (roundingRegion (D i) (q i))
      (roundingRegion (D j) (q j))) {x : X}
    (hx : ∀i,g x≤c-(q i).ε-((q i).r^2+(q i).δ)/2) :
    (∀s∈Icc (0:ℝ) 1, 2*τ < |aggregateComparison D q ε s x|) ∧
    (aggregateComparison D q ε 0 x≤0 ↔ aggregateComparison D q ε 1 x≤0) := by
  obtain ⟨i,hi⟩ := aggregateComparison_eq_some D q ε hε hsep x
  obtain ⟨hsep',hsign⟩ := comparisonFamily_deep (D i) (q i) (hx i)
  exact ⟨fun s hs=>by rw [hi]; exact
    (mul_le_mul_of_nonneg_left (hτ i) (by norm_num)).trans_lt (hsep' s hs), by
      rw [hi 0,hi 1]; exact hsign⟩

end Poincare4D.NativeFiniteCluster
