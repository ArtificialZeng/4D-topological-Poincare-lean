import ManifoldCassonRadius
import ManifoldImmersionGluing
import ActualArcDiskClearing

/-! The actual narrow Casson family glued to an entire manifold-valued
immersion. Remote original sheets are excluded from the chart by closedness
and the genuine fibers of the original clean arc. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.ManifoldArcRealization
open Set Metric Topology Function Filter Manifold
open Poincare4D.CleanArcRealization
open Poincare4D.CoreReembedding
open ActualArcCassonTransport ActualArcWholeMove
open scoped ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
variable {J : ModelWithCorners ℝ E H'}

def manifoldActualMove
    (D : PartialDiffeomorph 𝓘(ℝ,FourSpace) J FourSpace M ∞)
    (r:ℝ) (hr:0<r) (t:ℝ) (w:Plane) : M :=
  D (StraightArcCassonMove.move r hr t w)

def manifoldAmbientWindow
    (D : PartialDiffeomorph 𝓘(ℝ,FourSpace) J FourSpace M ∞)
    (W : Set M) (hW : IsOpen W) :
    PartialDiffeomorph 𝓘(ℝ,FourSpace) J FourSpace M ∞ where
  toFun := D
  invFun := D.symm
  source := D.source ∩ D ⁻¹' W
  target := D.target ∩ W
  map_source' x hx := ⟨D.map_source hx.1,hx.2⟩
  map_target' z hz := ⟨D.map_target hz.1,by
    change D (D.symm z)∈W
    exact (D.right_inv hz.1).symm ▸ hz.2⟩
  left_inv' x hx := D.left_inv hx.1
  right_inv' z hz := D.right_inv hz.1
  open_source := D.contMDiffOn.continuousOn.isOpen_inter_preimage D.open_source hW
  open_target := D.open_target.inter hW
  contMDiffOn_toFun := D.contMDiffOn.mono inter_subset_left
  contMDiffOn_invFun := D.symm.contMDiffOn.mono inter_subset_left

section WholeSource
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [T2Space N]
  [ChartedSpace H N] {I : ModelWithCorners ℝ Plane H}

omit [T2Space N] in
theorem exists_manifold_clean_endpoint_charts
    (a₀ b₀ : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (ha₀ : (0 : Plane)∈a₀.target) (hb₀ : (0 : Plane)∈b₀.target)
    (hab₀ : Disjoint a₀.source b₀.source)
    (D : PartialDiffeomorph 𝓘(ℝ,FourSpace) J FourSpace M ∞)
    (haxis : ∀ t∈Icc (0 : ℝ) 1,axis t∈D.source)
    (f : N → M) (hclosed : IsClosedMap f)
    (g₀ g₁ : Plane → M)
    (hca : ∀ x∈a₀.source,f x=g₀ (a₀ x))
    (hcb : ∀ x∈b₀.source,f x=g₁ (b₀ x))
    (hstart : (fun w => D (startAxis w))=ᶠ[𝓝 0] g₀)
    (hexit : (fun z => D (exitAxis z))=ᶠ[𝓝 0] g₁)
    (hcenter₀ : ∀ x,f x=D (axis 0) → x=a₀.symm 0)
    (hcenter₁ : ∀ x,f x=D (axis 1) → x=b₀.symm 0)
    (hinterior : ∀ t∈Ioo (0 : ℝ) 1,D (axis t)∉range f) :
    ∃ a b : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞,
    ∃ E : PartialDiffeomorph 𝓘(ℝ,FourSpace) J FourSpace M ∞,
      E.source⊆D.source ∧ (a : N → Plane)=a₀ ∧ (b : N → Plane)=b₀ ∧ (E : FourSpace → M)=D ∧
      (0 : Plane)∈a.target ∧ (0 : Plane)∈b.target ∧
      a.source⊆a₀.source ∧ b.source⊆b₀.source ∧ Disjoint a.source b.source ∧
      (∀ t∈Icc (0 : ℝ) 1,axis t∈E.source) ∧
      f ⁻¹' E.target⊆a.source∪b.source ∧
      (∀ x∈a.source,startAxis (a x)∈E.source ∧ f x=E (startAxis (a x))) ∧
      (∀ x∈b.source,exitAxis (b x)∈E.source ∧ f x=E (exitAxis (b x))) := by
  obtain ⟨R,hR,r,hr,h4r,hr₁,hRa,hDs,hDe,htrace⟩ :=
    exists_manifold_matched_radius_in_open D haxis g₀ g₁ hstart hexit
      (a₀.target∩b₀.target) (a₀.open_target.inter b₀.open_target) ⟨ha₀,hb₀⟩
  let A := sourcePatch a₀ R
  let B := sourcePatch b₀ R
  have hna (x : N) (hx : x∈A.source) : ‖A x‖≤R := by
    have hn : ‖a₀ x‖<R := by simpa [Metric.mem_ball] using hx.2
    exact hn.le
  have hnb (x : N) (hx : x∈B.source) : ‖B x‖≤R := by
    have hn : ‖b₀ x‖<R := by simpa [Metric.mem_ball] using hx.2
    exact hn.le
  have hA0 : a₀.symm 0∈A.source := by
    refine ⟨a₀.map_target ha₀,?_⟩
    change a₀ (a₀.symm 0)∈ball 0 R
    exact (a₀.right_inv ha₀).symm ▸ (by simpa using hR : (0 : Plane)∈ball 0 R)
  have hB0 : b₀.symm 0∈B.source := by
    refine ⟨b₀.map_target hb₀,?_⟩
    change b₀ (b₀.symm 0)∈ball 0 R
    exact (b₀.right_inv hb₀).symm ▸ (by simpa using hR : (0 : Plane)∈ball 0 R)
  let C : Set M := (fun t : ℝ => D (axis t)) '' Icc (0 : ℝ) 1
  have hpre : f ⁻¹' C⊆A.source∪B.source := by
    rintro x ⟨t,ht,he⟩
    by_cases ht₀ : t=0
    · subst t
      exact Or.inl (hcenter₀ x he.symm ▸ hA0)
    · by_cases ht₁ : t=1
      · subst t
        exact Or.inr (hcenter₁ x he.symm ▸ hB0)
      · exact False.elim ((hinterior t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),lt_of_le_of_ne ht.2 ht₁⟩)
          ⟨x,he.symm⟩)
  obtain ⟨W,hW,hCW,hfW⟩ := StraightArcWholeMove.exists_clean_neighborhood f hclosed
    (A.open_source.union B.open_source) hpre
  let E := manifoldAmbientWindow D W hW
  have haxisE (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) : axis t∈E.source :=
    ⟨haxis t ht,hCW ⟨t,ht,rfl⟩⟩
  let a := sourceWindow A (startAxis ⁻¹' E.source) (E.open_source.preimage continuous_startAxis)
  let b := sourceWindow B (exitAxis ⁻¹' E.source) (E.open_source.preimage continuous_exitAxis)
  have hame (x : N) (hx : x∈A.source) : f x=D (startAxis (A x)) :=
    (hca x hx.1).trans (hDs (A x) (hna x hx)).2.symm
  have hbme (x : N) (hx : x∈B.source) : f x=D (exitAxis (B x)) :=
    (hcb x hx.1).trans (hDe (B x) (hnb x hx)).2.symm
  have hclean : f ⁻¹' E.target⊆a.source∪b.source := by
    intro x hx
    rcases hfW hx.2 with hxa|hxb
    · left
      refine ⟨hxa,(hDs (A x) (hna x hxa)).1,?_⟩
      change D (startAxis (A x))∈W
      exact (hame x hxa) ▸ hx.2
    · right
      refine ⟨hxb,(hDe (B x) (hnb x hxb)).1,?_⟩
      change D (exitAxis (B x))∈W
      exact (hbme x hxb) ▸ hx.2
  refine ⟨a,b,E,(fun q hq => hq.1),rfl,rfl,rfl,?_,?_,?_,?_,?_,haxisE,hclean,?_,?_⟩
  · refine ⟨⟨ha₀,by simpa using hR⟩,?_⟩
    simpa [Set.mem_preimage,startAxis,axis] using haxisE 0 (by norm_num)
  · refine ⟨⟨hb₀,by simpa using hR⟩,?_⟩
    simpa [Set.mem_preimage,exitAxis,axis] using haxisE 1 (by norm_num)
  · exact fun x hx => hx.1.1
  · exact fun x hx => hx.1.1
  · exact hab₀.mono (fun x hx => hx.1.1) (fun x hx => hx.1.1)
  · intro x hx
    exact ⟨hx.2,hame x hx.1⟩
  · intro x hx
    exact ⟨hx.2,hbme x hx.1⟩


variable [T2Space M] [CompactlyCoherentSpace M]

theorem exists_manifold_whole_move_in_clean_chart
    (a b : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (ha0 : (0 : Plane)∈a.target) (hb0 : (0 : Plane)∈b.target)
    (hab : Disjoint a.source b.source)
    (E : PartialDiffeomorph 𝓘(ℝ,FourSpace) J FourSpace M ∞)
    (haxisE : ∀ t∈Icc (0 : ℝ) 1,axis t∈E.source)
    (f : N → M) (hf : ContMDiff I J ∞ f)
    (himm : ∀ x,IsDiffImmersionAt I J f x) (hproper : IsProperMap f)
    (hclean : f ⁻¹' E.target⊆a.source∪b.source)
    (hstartE : ∀ x∈a.source,startAxis (a x)∈E.source ∧ f x=E (startAxis (a x)))
    (hexitE : ∀ x∈b.source,exitAxis (b x)∈E.source ∧ f x=E (exitAxis (b x))) :
    ∃ R : ℝ,0<R ∧ ∃ r : ℝ,∃ hr : 0<r,4*r<R ∧
      closedBall (0 : Plane) R⊆a.target∩b.target ∧
      (∀ s∈Icc (0 : ℝ) (1+r^2),∀ w : Plane,‖w‖≤4*r → ((s : Plane),w)∈E.source) ∧
    ∃ K : Set N,IsCompact K ∧ K⊆(sourcePatch a R).source ∧
    ∃ G : ℝ → N → M,
      ContMDiff (𝓘(ℝ,ℝ).prod I) J ∞ (fun p : ℝ × N => G p.1 p.2) ∧
      (∀ t x,IsDiffImmersionAt I J (G t) x) ∧
      (∀ x,G 0 x=f x) ∧ (∀ t x,x∉K → G t x=f x) ∧
      (∀ t,IsProperMap (G t)) ∧
      (∀ t x,x∈a.source → StraightArcCassonMove.move r hr t (a x)∈E.source ∧
        G t x=manifoldActualMove E r hr t (a x)) ∧
      (∀ x y,G 1 x=G 1 y ↔ f x=f y ∨
        StraightArcWholeMove.crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r x y ∨
        StraightArcWholeMove.crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r y x) := by
  obtain ⟨R,hR,r,hr,h4r,hr₁,hRa,hDs,hDe,htrace⟩ :=
    exists_manifold_matched_radius_in_open E haxisE (fun w => E (startAxis w)) (fun z => E (exitAxis z))
      (Filter.EventuallyEq.refl _ _) (Filter.EventuallyEq.refl _ _)
      (a.target∩b.target) (a.open_target.inter b.open_target) ⟨ha0,hb0⟩
  let p := sourcePatch a R
  have hptarget : closedBall (0 : Plane) (4*r)⊆p.target := by
    intro z hz
    have hn : ‖z‖≤4*r := by simpa using hz
    exact ⟨(hRa (by simpa using hn.trans h4r.le)).1,
      by simpa [Metric.mem_ball] using hn.trans_lt h4r⟩
  let K := p.symm '' closedBall (0 : Plane) (4*r)
  have hK : IsCompact K := (isCompact_closedBall (0 : Plane) (4*r)).image_of_continuousOn
    (p.symm.contMDiffOn.continuousOn.mono hptarget)
  have hKp : K⊆p.source := by
    rintro x ⟨z,hz,rfl⟩
    exact p.map_target (hptarget hz)
  have hKa : K⊆a.source := fun x hx => (hKp hx).1
  have hfc : MapsTo f p.source E.target := by
    intro x hx
    rw [(hstartE x hx.1).2]
    exact E.map_source (hstartE x hx.1).1
  have htraceA (t : ℝ) (x : N) (hx : x∈a.source) :
      StraightArcCassonMove.move r hr t (a x)∈E.source := by
    by_cases hn : ‖a x‖≤4*r
    · exact htrace _ (StraightArcCassonMove.move_height_bounds r hr t (a x)) (a x) hn
    · rw [StraightArcCassonMove.move_fixed r hr t (le_of_not_ge hn)]
      exact (hstartE x hx).1
  have hzero (x : N) (hx : x∈p.source) : startAxis (p x)=E.symm (f x) := by
    rw [(hstartE x hx.1).2]
    exact (E.left_inv (hstartE x hx.1).1).symm
  have hfix (t : ℝ) (x : N) (hx : x∈p.source) (hxK : x∉K) :
      StraightArcCassonMove.move r hr t (p x)=E.symm (f x) := by
    have hn : 4*r≤‖p x‖ := by
      apply le_of_not_gt
      intro hh
      exact hxK ⟨p x,by simpa using hh.le,p.left_inv hx⟩
    rw [StraightArcCassonMove.move_fixed r hr t hn]
    exact hzero x hx
  obtain ⟨G,hG,hGi,hG0,hGfix,hGlocal⟩ :=
    exists_whole_manifold_immersion_family p E.symm f hf himm
      (StraightArcCassonMove.move r hr) (StraightArcCassonMove.contDiff_move r hr)
      (fun t z _ => move_isDiffImmersionAt r hr t z) hK.isClosed hKp hfc
      (fun t x hx => htraceA t x hx.1)
      (fun x hx => (StraightArcCassonMove.move_initial r hr (p x)).trans (hzero x hx)) hfix
  have hproperG (t : ℝ) : IsProperMap (G t) :=
    TransportedMarkedCasson.proper_of_fixed_off_compact hproper
      (hG.continuous.comp (continuous_const.prodMk continuous_id)) hK (hGfix t)
  have hlocalA (t : ℝ) (x : N) (hx : x∈a.source) : G t x=manifoldActualMove E r hr t (a x) := by
    by_cases hxp : x∈p.source
    · exact hGlocal t x hxp
    · have hxK : x∉K := fun hk => hxp (hKp hk)
      have hn : R≤‖a x‖ := by
        apply le_of_not_gt
        intro hh
        exact hxp ⟨hx,by simpa [Metric.mem_ball] using hh⟩
      rw [hGfix t x hxK]
      unfold manifoldActualMove
      rw [StraightArcCassonMove.move_fixed r hr t (h4r.le.trans hn)]
      exact (hstartE x hx).2
  have hfixA (t : ℝ) (x : N) (hx : x∉a.source) : G t x=f x :=
    hGfix t x (fun hk => hx (hKa hk))
  have hfibers (x y : N) : G 1 x=G 1 y ↔ f x=f y ∨
      StraightArcWholeMove.crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r x y ∨
      StraightArcWholeMove.crossingPair a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph r y x :=
    StraightArcWholeMove.whole_final_fibers a.toOpenPartialHomeomorph b.toOpenPartialHomeomorph
      E.toOpenPartialHomeomorph f (G 1) r hr hab hclean
      (fun x hx => (hstartE x hx).2) (fun x hx => (hexitE x hx).2)
      (fun x hx => (hstartE x hx).1) (fun x hx => (hexitE x hx).1)
      (htraceA 1) (hlocalA 1) (hfixA 1) x y
  exact ⟨R,hR,r,hr,h4r,hRa,htrace,K,hK,hKp,G,hG,hGi,hG0,hGfix,hproperG,
    fun t x hx => ⟨htraceA t x hx,hlocalA t x hx⟩,hfibers⟩

end WholeSource

end Poincare4D.ManifoldArcRealization
