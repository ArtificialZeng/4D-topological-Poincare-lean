import I3CArcStability

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open I3MarkedAmbient

variable {P A : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The same parameter neighborhood controls every pair of the compact arc,
including coincident source points where local derivative control is needed. -/
theorem compact_arc_family_stable {F : A × ℝ → P × ℝ} {V : Set A}
    (hV : IsOpen V) {p : A} (hp : p ∈ V)
    (hF : ContMDiffOn 𝓘(ℝ,A × ℝ) productModel ∞ F (V ×ˢ univ))
    {J : Set ℝ} (hJ : IsCompact J) (hInj : InjOn (fun z => F (p,z)) J)
    (hRank : ∀ z ∈ J, Injective (mfderiv 𝓘(ℝ,ℝ) productModel (fun w => F (p,w)) z)) :
    ∀ᶠ q in 𝓝 p, q ∈ V ∧ InjOn (fun z => F (q,z)) J ∧
      ∀ z ∈ J, Injective (mfderiv 𝓘(ℝ,ℝ) productModel (fun w => F (q,w)) z) := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have hOpen : IsOpen (V ×ˢ (univ : Set ℝ)) := hV.prod isOpen_univ
  let A₁ (q : A × (J × J)) := F (q.1,q.2.1.val)
  let A₂ (q : A × (J × J)) := F (q.1,q.2.2.val)
  have hA₁ : ContinuousOn A₁ (V ×ˢ (univ : Set (J × J))) :=
    hF.continuousOn.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd))).continuousOn (fun _ h => ⟨h.1,mem_univ _⟩)
  have hA₂ : ContinuousOn A₂ (V ×ˢ (univ : Set (J × J))) :=
    hF.continuousOn.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_snd.comp continuous_snd))).continuousOn (fun _ h => ⟨h.1,mem_univ _⟩)
  have hPair (z : J × J) : ∀ᶠ q : A × (J × J) in 𝓝 (p,z),
      A₁ q = A₂ q → q.2.1 = q.2.2 := by
    by_cases he : z.1 = z.2
    · obtain ⟨S,r,hS,hpS,hr,_,hLoc⟩ := product_arc_family_local_stability hOpen hF
        ⟨hp,mem_univ z.1.val⟩ (hRank z.1.val z.1.property)
      let O : Set J := Subtype.val ⁻¹' ball z.1.val r
      have hO : IsOpen O := isOpen_ball.preimage continuous_subtype_val
      have hz : z.1 ∈ O := mem_ball_self hr
      filter_upwards [(hS.prod (hO.prod hO)).mem_nhds
        (show (p,z) ∈ S ×ˢ (O ×ˢ O) from ⟨hpS,hz,he ▸ hz⟩)] with q hq hEq
      exact Subtype.ext ((hLoc q.1 hq.1).1 hq.2.1 hq.2.2 hEq)
    · have hn : A₁ (p,z) ≠ A₂ (p,z) := fun h => he
        (Subtype.ext (hInj z.1.property z.2.property h))
      let T := (V ×ˢ (univ : Set (J × J))) ∩ (fun q => (A₁ q,A₂ q)) ⁻¹' (diagonal (P × ℝ))ᶜ
      have hT : IsOpen T :=
        (hA₁.prodMk hA₂).isOpen_inter_preimage (hV.prod isOpen_univ) isClosed_diagonal.isOpen_compl
      filter_upwards [hT.mem_nhds (show (p,z) ∈ T from ⟨⟨hp,mem_univ _⟩,hn⟩)] with q hq hq'
      exact (hq.2 hq').elim
  have hAll : ∀ᶠ q in 𝓝 p, ∀ z : J × J, F (q,z.1.val) = F (q,z.2.val) → z.1 = z.2 := by
    have h := (isCompact_univ : IsCompact (univ : Set (J × J))).eventually_forall_of_forall_eventually
      (P := fun q z => F (q,z.1.val) = F (q,z.2.val) → z.1 = z.2) (fun z _ => hPair z)
    exact h.mono fun q h z => h z (mem_univ z)
  have hAllRank : ∀ᶠ q in 𝓝 p, ∀ z : J,
      Injective (mfderiv 𝓘(ℝ,ℝ) productModel (fun w => F (q,w)) z.val) := by
    have h := (isCompact_univ : IsCompact (univ : Set J)).eventually_forall_of_forall_eventually (x₀ := p)
      (P := fun q z => Injective (mfderiv 𝓘(ℝ,ℝ) productModel (fun w => F (q,w)) z.val)) ?_
    · exact h.mono fun q h z => h z (mem_univ z)
    · intro z _
      obtain ⟨S,r,hS,hpS,hr,_,hLoc⟩ := product_arc_family_local_stability hOpen hF
        ⟨hp,mem_univ z.val⟩ (hRank z.val z.property)
      let O : Set J := Subtype.val ⁻¹' ball z.val r
      have hO : IsOpen O := isOpen_ball.preimage continuous_subtype_val
      filter_upwards [(hS.prod hO).mem_nhds (show (p,z) ∈ S ×ˢ O from ⟨hpS,mem_ball_self hr⟩)]
        with q hq
      exact (hLoc q.1 hq.1).2 _ hq.2
  filter_upwards [hV.mem_nhds hp,hAll,hAllRank] with q hq hi hr
  exact ⟨hq,fun x hx y hy h => congrArg Subtype.val (hi (⟨x,hx⟩,⟨y,hy⟩) h),
    fun z hz => hr ⟨z,hz⟩⟩

end Poincare4D.H1.Handle.I3C
