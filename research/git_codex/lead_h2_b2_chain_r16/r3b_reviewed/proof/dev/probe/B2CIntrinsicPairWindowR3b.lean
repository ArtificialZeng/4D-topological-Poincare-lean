import B2CStandaloneTransferR3b
import B2CBandedOrderR3

noncomputable section
set_option autoImplicit false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {A : AdmissibleInputR3 D}

/-- The two-point interval is taken in the compact carrier. In particular
its endpoint levels and its critical set are tests on the carrier. -/
structure B2CIntrinsicPairWindowR3b (S : AdmissibleState A) (p q : W U) where
  a : ℝ
  b : ℝ
  a_in : A.δ < a
  b_in : b < 1 - A.δ
  p_in : S.val.f p ∈ Ioo a b
  q_in : S.val.f q ∈ Ioo a b
  critical_closed : ∀ x ∈ Crit S.val, S.val.f x ∈ Icc a b ↔ x = p ∨ x = q

namespace B2CIntrinsicPairWindowR3b
variable {S : AdmissibleState A} {p q : W U}

def carrierBand (J : B2CIntrinsicPairWindowR3b S p q) : Set (W U) :=
  Z.carrier ∩ S.val.f ⁻¹' Icc J.a J.b

theorem carrierBand_compact (J : B2CIntrinsicPairWindowR3b S p q) :
    IsCompact J.carrierBand :=
  Z.compact.inter_right (isClosed_Icc.preimage S.val.smooth.continuous)

theorem endpoints_regular (J : B2CIntrinsicPairWindowR3b S p q)
    {x : W U} (hx : x ∈ Z.carrier) (h : S.val.f x = J.a ∨ S.val.f x = J.b) :
    ¬ IsCriticalPointAt nativeModel S.val.f x := by
  intro hCrit
  have hab : J.a ≤ J.b := J.p_in.1.le.trans J.p_in.2.le
  have hxBand : S.val.f x ∈ Icc J.a J.b := h.elim
    (fun e => e.symm ▸ left_mem_Icc.mpr hab)
    (fun e => e.symm ▸ right_mem_Icc.mpr hab)
  rcases (J.critical_closed x ⟨hx,hCrit⟩).mp hxBand with rfl | rfl
  · exact h.elim J.p_in.1.ne.symm J.p_in.2.ne
  · exact h.elim J.q_in.1.ne.symm J.q_in.2.ne

theorem protected_active_side (J : B2CIntrinsicPairWindowR3b S p q)
    {x : W U} (hx : x ∈ J.carrierBand) (hN : x ∈ closure D.N) : x ∈ A.side :=
  b2c_active_fixed_point_side (S := S.val) A.toPredecessor ⟨hN,hx.1⟩ J.a_in J.b_in hx.2

end B2CIntrinsicPairWindowR3b

/-- Finite critical heights in the carrier give a compact adjacent
window for any admissible state, regardless of the exterior height. -/
theorem exists_intrinsic_inversion_windowR3b (S : AdmissibleState A)
    (hInj : InjOn S.val.f (Crit S.val)) {p q : W U}
    (hpq : (p,q) ∈ B2CInversions S.val)
    (hadj : ∀ x ∈ Crit S.val, S.val.f x ∉ Ioo (S.val.f p) (S.val.f q)) :
    Nonempty (B2CIntrinsicPairWindowR3b S p q) := by
  classical
  let f := S.val.f
  let V := (S.val.critical.image f).toFinset
  have hV (x : W U) (hx : x ∈ Crit S.val) : f x ∈ V :=
    (Set.Finite.mem_toFinset _).mpr ⟨x,hx,rfl⟩
  let L := insert A.δ (V.filter (fun t => t < f p))
  let H := insert (1-A.δ) (V.filter (fun t => f q < t))
  have hL : L.Nonempty := Finset.insert_nonempty _ _
  have hH : H.Nonempty := Finset.insert_nonempty _ _
  let a₀ := L.max' hL
  let b₀ := H.min' hH
  have haδ : A.δ ≤ a₀ := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hbδ : b₀ ≤ 1-A.δ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hap : a₀ < f p := by
    rw [Finset.max'_lt_iff]
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact (S.property p hpq.1).1
    · exact (Finset.mem_filter.mp ht).2
  have hqb : f q < b₀ := by
    rw [Finset.lt_min'_iff]
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact (S.property q hpq.2.1).2
    · exact (Finset.mem_filter.mp ht).2
  let a := (a₀+f p)/2
  let b := (f q+b₀)/2
  have hlo : a₀ < a ∧ a < f p := by dsimp [a]; constructor <;> linarith
  have hhi : f q < b ∧ b < b₀ := by dsimp [b]; constructor <;> linarith
  have hpq' : f p < f q := hpq.2.2.1
  have hp : f p ∈ Ioo a b := ⟨hlo.2,hpq'.trans hhi.1⟩
  have hq : f q ∈ Ioo a b := ⟨hlo.2.trans hpq',hhi.1⟩
  refine ⟨⟨a,b,haδ.trans_lt hlo.1,hhi.2.trans_le hbδ,hp,hq,?_⟩⟩
  intro x hx
  constructor
  · intro hw
    have h1 : f p ≤ f x := by
      by_contra! hh
      have hle : f x ≤ a₀ := Finset.le_max' _ _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨hV _ hx,hh⟩))
      exact (not_lt_of_ge hle) (hlo.1.trans_le hw.1)
    have h2 : f x ≤ f q := by
      by_contra! hh
      have hle : b₀ ≤ f x := Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨hV _ hx,hh⟩))
      exact (not_lt_of_ge hle) (hw.2.trans_lt hhi.2)
    rcases h1.eq_or_lt with he | hlt
    · exact Or.inl (hInj hx hpq.1 he.symm)
    · rcases h2.eq_or_lt with he | hu
      · exact Or.inr (hInj hx hpq.2.1 he)
      · exact (hadj x hx ⟨hlt,hu⟩).elim
  · rintro (rfl | rfl)
    · exact Ioo_subset_Icc_self hp
    · exact Ioo_subset_Icc_self hq

/-- Compact intrinsic pair geometry is automatic. The remaining
supported cutoff is the only input to the finite-sorting stage. -/
def B2CIntrinsicInversionCutoffSupplyR3b (A : AdmissibleInputR3 D) : Prop :=
  ∀ (S : AdmissibleState A), InjOn S.val.f (Crit S.val) →
    ∀ p q, (p,q) ∈ B2CInversions S.val →
      (∀ x ∈ Crit S.val, S.val.f x ∉ Ioo (S.val.f p) (S.val.f q)) →
      ∀ J : B2CIntrinsicPairWindowR3b S p q,
      ∃ C : B2CChunkTrajectoryCutoff S.val p q, C.a = J.a ∧ C.b = J.b

variable [T2Space P]

theorem b2s2R3b_of_intrinsic_inversion_cutoffs [SecondCountableTopology P]
    (H : B2CIntrinsicInversionCutoffSupplyR3b A) : B2S2R3b A := by
  letI : SigmaCompactSpace (W U) := b2c_ambient_sigmaCompactR3b
  apply b2s2R3_of_chunk_cutoffs A.toPredecessor
  intro S hinj p q hpq hadj
  obtain ⟨J⟩ := exists_intrinsic_inversion_windowR3b (A := A) S hinj hpq hadj
  obtain ⟨C,ha,hb⟩ := H S hinj p q hpq hadj J
  exact ⟨C,ha.symm ▸ J.a_in,hb.symm ▸ J.b_in⟩

end Poincare4D.B2S.StandaloneR3b
