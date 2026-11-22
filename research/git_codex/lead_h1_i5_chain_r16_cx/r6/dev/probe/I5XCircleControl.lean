import I5XCircleWindows

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H1.Handle.I5X
open I3Middle (I ConvexWindow)

variable {M Z : Type} [TopologicalSpace M] [MetricSpace Z] {G : Set M} {L : C(Z,M)}

/-- A local connector defined on an open neighborhood of the exact graph
of the original path, with the diagonal kept fixed at every time. -/
structure CircleSourceControl (L : C(Z,M)) (G : Set M) where
  domain : Set (Z × M)
  open_domain : IsOpen domain
  graph_mem : ∀ t, (t,L t) ∈ domain
  read : I × (Z × M) → M
  continuous_read : ContinuousOn read (Prod.snd ⁻¹' domain)
  zero : ∀ q ∈ domain, read (0,q) = L q.1
  diag : ∀ u t, read (u,t,L t) = L t
  read_mem : ∀ u q, q ∈ domain → L q.1 ∈ G → read (u,q) ∈ G

def initialControl (L : C(Z,M)) (G : Set M) : CircleSourceControl L G where
  domain := univ
  open_domain := isOpen_univ
  graph_mem _ := mem_univ _
  read z := L z.2.1
  continuous_read := (L.continuous.comp continuous_snd.fst).continuousOn
  zero _ _ := rfl
  diag _ _ := rfl
  read_mem _ _ _ h := h

def windowTime (W : TimedWindow L G) (u : I) (t : Z) : I :=
  ⟨(u:ℝ)*W.weight t,
    mul_nonneg u.property.1 (W.weight_bounds t).1,
    by
      have h := mul_le_mul_of_nonneg_left (W.weight_bounds t).2 u.property.1
      rw [mul_one] at h
      exact h.trans u.property.2⟩

theorem windowTime_continuous (W : TimedWindow L G) :
    Continuous (fun z : I × Z => windowTime W z.1 z.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).mul
    (W.weight.continuous.comp continuous_snd)

theorem windowTime_zero (W : TimedWindow L G) (t : Z) : windowTime W 0 t = 0 := by
  apply Subtype.ext
  change (0:ℝ)*_ = 0
  exact zero_mul _

theorem windowTime_mask_zero (W : TimedWindow L G) (u : I) (t : Z) (ht : W.weight t = 0) :
    windowTime W u t = 0 := by
  apply Subtype.ext
  change (u:ℝ)*W.weight t = 0
  rw [ht,mul_zero]

theorem windowTime_one (W : TimedWindow L G) (t : Z) (ht : W.weight t = 1) :
    windowTime W 1 t = 1 := by
  apply Subtype.ext
  change (1:ℝ)*W.weight t = 1
  rw [ht,one_mul]

def stageDomain (Q : CircleSourceControl L G) (W : TimedWindow L G) : Set (Z × M) :=
  {q | q ∈ Q.domain ∧ (q.1 ∈ W.support →
    q.2 ∈ W.chart.region ∧ ∀ u, Q.read (u,q) ∈ W.chart.region)}

theorem stageDomain_open (Q : CircleSourceControl L G) (W : TimedWindow L G) :
    IsOpen (stageDomain Q W) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  have hD := Q.open_domain.mem_nhds hq.1
  by_cases ht : q.1 ∈ W.support
  · obtain ⟨hy,hu⟩ := hq.2 ht
    have hy' := (W.chart.open_region.preimage continuous_snd).mem_nhds hy
    have hAll : ∀ᶠ q' in 𝓝 q, ∀ u : I, Q.read (u,q') ∈ W.chart.region := by
      have hU : ∀ᶠ q' in 𝓝 q, ∀ u ∈ (univ : Set I), Q.read (u,q') ∈ W.chart.region :=
        isCompact_univ.eventually_forall_of_forall_eventually (fun u _ => by
          have hc : ContinuousAt Q.read (u,q) :=
            Q.continuous_read.continuousAt ((Q.open_domain.preimage continuous_snd).mem_nhds hq.1)
          have hs : Continuous (fun z : (Z × M) × I => (z.2,z.1)) :=
            continuous_snd.prodMk continuous_fst
          have hcomp : ContinuousAt (fun z : (Z × M) × I => Q.read (z.2,z.1)) (q,u) :=
            hc.comp (f := fun z : (Z × M) × I => (z.2,z.1)) hs.continuousAt
          exact hcomp.preimage_mem_nhds (W.chart.open_region.mem_nhds (hu u)))
      exact hU.mono (fun _ h u => h u (mem_univ _))
    filter_upwards [hD,hy',hAll] with v hv hyv huv
    exact ⟨hv,fun _ => ⟨hyv,huv⟩⟩
  · have ho := (W.closed_support.isOpen_compl.preimage continuous_fst).mem_nhds ht
    filter_upwards [hD,ho] with v hv htv
    exact ⟨hv,fun hs => (htv hs).elim⟩

theorem stageDomain_graph (Q : CircleSourceControl L G) (W : TimedWindow L G) (t : Z) :
    (t,L t) ∈ stageDomain Q W :=
  ⟨Q.graph_mem t,fun ht => ⟨W.read_support ht,fun u => (Q.diag u t).symm ▸ W.read_support ht⟩⟩

def chartUpdate (Q : CircleSourceControl L G) (W : TimedWindow L G) (z : I × (Z × M)) : M :=
  W.chart.blend (windowTime W z.1 z.2.1,Q.read z,z.2.2)

def stageRead (Q : CircleSourceControl L G) (W : TimedWindow L G) (z : I × (Z × M)) : M :=
  if W.weight z.2.1 ≠ 0 then chartUpdate Q W z else Q.read z

theorem stageRead_continuous (Q : CircleSourceControl L G) (W : TimedWindow L G) :
    ContinuousOn (stageRead Q W) (Prod.snd ⁻¹' stageDomain Q W) := by
  let A : Set (I × (Z × M)) := Prod.snd ⁻¹' stageDomain Q W
  let S : Set (I × (Z × M)) := {z | W.weight z.2.1 ≠ 0}
  let K : Set (I × (Z × M)) := (fun z => z.2.1) ⁻¹' W.support
  have hS : IsOpen S :=
    (isClosed_eq (W.weight.continuous.comp continuous_snd.fst) continuous_const).isOpen_compl
  have hK : IsClosed K := W.closed_support.preimage continuous_snd.fst
  have hSK : closure S ⊆ K :=
    closure_minimal (fun z hz => by
      by_contra h
      exact hz (W.zero_off_support z.2.1 h)) hK
  have hQR : ContinuousOn Q.read A := Q.continuous_read.mono (fun _ hz => hz.1)
  have hB : ContinuousOn (chartUpdate Q W) (A ∩ closure S) := by
    have ht : Continuous (fun z : I × (Z × M) => windowTime W z.1 z.2.1) :=
      (windowTime_continuous W).comp (continuous_fst.prodMk continuous_snd.fst)
    apply W.chart.continuous_blend.comp
      (ht.continuousOn.prodMk ((hQR.mono inter_subset_left).prodMk
        continuous_snd.snd.continuousOn))
    intro z hz
    have h := hz.1.2 (hSK hz.2)
    exact ⟨mem_univ _,h.2 z.1,h.1⟩
  change ContinuousOn (fun z => if W.weight z.2.1 ≠ 0 then chartUpdate Q W z else Q.read z) A
  apply ContinuousOn.if _ hB (hQR.mono inter_subset_left)
  intro z hz
  have hk := hSK hz.2.1
  have hn : W.weight z.2.1 = 0 := by
    by_contra h
    exact hz.2.2 (hS.interior_eq.symm ▸ (show z ∈ S from h))
  have h := hz.1.2 hk
  unfold chartUpdate
  rw [windowTime_mask_zero W z.1 z.2.1 hn]
  exact W.chart.zero _ _ (h.2 z.1) h.1

theorem stageRead_zero (Q : CircleSourceControl L G) (W : TimedWindow L G)
    (q : Z × M) (hq : q ∈ stageDomain Q W) : stageRead Q W (0,q) = L q.1 := by
  unfold stageRead
  split
  · rename_i h
    have hl := hq.2 (by_contra (fun hs => h (W.zero_off_support q.1 hs)))
    rw [chartUpdate,windowTime_zero]
    exact (W.chart.zero _ _ (hl.2 0) hl.1).trans (Q.zero q hq.1)
  · exact Q.zero q hq.1

theorem stageRead_diag (Q : CircleSourceControl L G) (W : TimedWindow L G) (u : I) (t : Z) :
    stageRead Q W (u,t,L t) = L t := by
  unfold stageRead
  split
  · rename_i h
    have ht : t ∈ W.support := by_contra (fun hn => h (W.zero_off_support t hn))
    rw [chartUpdate,Q.diag]
    exact W.chart.diag _ _ (W.read_support ht)
  · exact Q.diag u t

theorem stageRead_mem (Q : CircleSourceControl L G) (W : TimedWindow L G)
    (u : I) (q : Z × M) (hq : q ∈ stageDomain Q W) (ht : L q.1 ∈ G) :
    stageRead Q W (u,q) ∈ G := by
  unfold stageRead
  split
  · rename_i h
    have hl := hq.2 (by_contra (fun hs => h (W.zero_off_support q.1 hs)))
    exact W.chart.subset (W.chart.blend_mem _ _ _ (hl.2 u) hl.1)
  · exact Q.read_mem u q hq.1 ht

/-- A new convex blend is continuous through its zero-weight seam. At the
final time it preserves every point already joined, and settles its own core. -/
def extendControl (Q : CircleSourceControl L G) (W : TimedWindow L G) : CircleSourceControl L G where
  domain := stageDomain Q W
  open_domain := stageDomain_open Q W
  graph_mem := stageDomain_graph Q W
  read := stageRead Q W
  continuous_read := stageRead_continuous Q W
  zero := stageRead_zero Q W
  diag := stageRead_diag Q W
  read_mem := stageRead_mem Q W

theorem extendControl_keeps (Q : CircleSourceControl L G) (W : TimedWindow L G)
    {q : Z × M} (hq : q ∈ (extendControl Q W).domain) (h : Q.read (1,q) = q.2) :
    (extendControl Q W).read (1,q) = q.2 := by
  change stageRead Q W (1,q) = q.2
  unfold stageRead
  split
  · rename_i hn
    have hl := hq.2 (by_contra (fun hs => hn (W.zero_off_support q.1 hs)))
    rw [chartUpdate,h]
    exact W.chart.diag _ _ hl.1
  · exact h

theorem extendControl_finishes (Q : CircleSourceControl L G) (W : TimedWindow L G)
    {q : Z × M} (hq : q ∈ (extendControl Q W).domain) (h : W.weight q.1 = 1) :
    (extendControl Q W).read (1,q) = q.2 := by
  have hn : W.weight q.1 ≠ 0 := by rw [h]; exact one_ne_zero
  have hl := hq.2 (by_contra (fun hs => hn (W.zero_off_support q.1 hs)))
  change stageRead Q W (1,q) = q.2
  unfold stageRead
  rw [ite_eq_left hn,chartUpdate,windowTime_one W q.1 h]
  exact W.chart.one _ _ (hl.2 1) hl.1

end Poincare4D.H1.Handle.I5X
