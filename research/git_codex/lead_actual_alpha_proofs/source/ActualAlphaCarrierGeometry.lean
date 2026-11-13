import ActualAlphaTree
import IdealHoles
import Mathlib.Topology.Connected.Clopen
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAlphaDesign
open Set Metric Topology
open Poincare4D.IdealDesign
open Poincare4D.IdealHandleModel
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- Recover the radial parameter from a charted point. -/
theorem chart_height_read (X : Annular) : (‖(chart X : ℂ × ℂ).2‖-1)/3 = (X : Ambient).2.1 := by
  change (‖(rawChart X).2‖-1)/3 = _
  rw [norm_rawChart (by dsimp [radial]; linarith [X.2.1])]
  dsimp [radial]; ring

theorem handleHole_height_lower {e : List Bool} {p : List Step} {x : Handle}
    (hx : x ∈ handleHole e p) : leftEndpoint e ≤ (‖(x : ℂ × ℂ).2‖-1)/3 := by
  obtain ⟨X,hX,rfl⟩ := hx
  rw [chart_height_read]
  exact hX.2.1

theorem endpoint_not_interior_handleHole {e : List Bool} {p : List Step} (X : Annular)
    (hx : (X : Ambient).2.1 = leftEndpoint e) : chart X ∉ interior (handleHole e p) := by
  intro hi
  let O : Set Annular := chart ⁻¹' interior (handleHole e p)
  have hO : IsOpen O := isOpen_interior.preimage continuous_chart
  have hopen : IsOpenMap (fun X : Annular => (X : Ambient).2.1) :=
    (isOpenMap_fst.comp isOpenMap_snd).domRestrict isOpen_annularDomain
  have hsubset : (fun X : Annular => (X : Ambient).2.1) '' O ⊆ Ici (leftEndpoint e) := by
    rintro t ⟨Y,hY,rfl⟩
    have hh := handleHole_height_lower (interior_subset hY)
    rwa [chart_height_read] at hh
  have hmem : leftEndpoint e ∈ interior (Ici (leftEndpoint e)) :=
    interior_maximal hsubset (hopen O hO) ⟨X,hi,hx⟩
  simpa only [interior_Ici,mem_Ioi,lt_self_iff_false] using hmem

theorem handleHole_disjoint_central (e : List Bool) (p : List Step) : Disjoint (handleHole e p) typeIII :=
  (typeIII_disjoint_chart.mono_right (image_subset_range _ _)).symm

theorem handleHoles_disjoint {S : CantorTreeCode} (hP : IsPathDesign (pathDesignOf S))
    {e f : List Bool} {p r : List Step} (hp : p ∈ pathDesignOf S e) (hr : r ∈ pathDesignOf S f)
    (hne : e ≠ f ∨ p ≠ r) : Disjoint (handleHole e p) (handleHole f r) := by
  rw [Set.disjoint_left]
  rintro x ⟨X,hX,rfl⟩ ⟨Y,hY,he⟩
  have heq := chart_injective he
  subst Y
  exact Set.disjoint_left.1 (closedHole_disjoint hP hp hr hne) hX hY

theorem hole_face_mem_carrier {S : CantorTreeCode} (hP : IsPathDesign (pathDesignOf S))
    {e : List Bool} {p : List Step} (hp : p ∈ pathDesignOf S e) (X : Annular)
    (hX : chart X ∈ handleHole e p) (he : (X : Ambient).2.1 = leftEndpoint e) :
    chart X ∈ designCarrier S := by
  rintro (hc | hh)
  · exact Set.disjoint_left.1 (handleHole_disjoint_central e p) hX (interior_subset hc)
  · simp only [mem_iUnion] at hh
    obtain ⟨f,r,hr,hf⟩ := hh
    by_cases heq : e = f ∧ p = r
    · obtain ⟨rfl,rfl⟩ := heq
      exact endpoint_not_interior_handleHole X he hf
    · have hne : e ≠ f ∨ p ≠ r := by tauto
      exact Set.disjoint_left.1 (handleHoles_disjoint hP hp hr hne) hX (interior_subset hf)

theorem typeIII_closed : IsClosed typeIII :=
  (isClosed_le ((continuous_fst.comp continuous_subtype_val).norm) continuous_const).inter
    (isClosed_le ((continuous_snd.comp continuous_subtype_val).norm) continuous_const)

theorem central_frontier_nonempty : (frontier typeIII).Nonempty := by
  have hset : handleSet = closedBall (0 : ℂ) 4 ×ˢ ball (0 : ℂ) 4 := by
    ext z; simp [handleSet]
  have hc : Convex ℝ handleSet := by
    rw [hset]; exact (convex_closedBall _ _).prod (convex_ball _ _)
  haveI : PreconnectedSpace Handle := isPreconnected_iff_preconnectedSpace.1 hc.isPreconnected
  apply nonempty_frontier_iff.2
  refine ⟨typeIII_nonempty,?_⟩
  let z : Handle := ⟨((4 : ℂ),0),by norm_num [handleSet]⟩
  have hz : z ∉ typeIII := by norm_num [z,typeIII]
  intro he; exact hz (he ▸ mem_univ z)

theorem central_frontier_mem_carrier (S : CantorTreeCode) {x : Handle}
    (hx : x ∈ frontier typeIII) : x ∈ designCarrier S := by
  have hC := typeIII_closed.frontier_subset hx
  have hn := (mem_frontier_iff_notMem_interior hC).1 hx
  rintro (hc | hh)
  · exact hn hc
  · simp only [mem_iUnion] at hh
    obtain ⟨e,p,hp,hH⟩ := hh
    exact Set.disjoint_left.1 (handleHole_disjoint_central e p) (interior_subset hH) hC

theorem protected_mem_carrier (S : CantorTreeCode) : protectedCollar ⊆ designCarrier S := by
  intro x hx
  change 7/2 ≤ ‖(x : ℂ × ℂ).1‖ at hx
  rintro (hc | hh)
  · have hc' := (interior_subset hc).1
    change ‖(x : ℂ × ℂ).1‖ ≤ 3 at hc'
    linarith
  · simp only [mem_iUnion] at hh
    obtain ⟨e,p,hp,hH⟩ := hh
    obtain ⟨X,hX,he⟩ := interior_subset hH
    have hnorm := (closedHole_subset_coreU e p hX).2
    have hbase : ‖(x : ℂ × ℂ).1‖ = ‖(X : Ambient).2.2‖ := by rw [← he]; rfl
    rw [hbase] at hx
    linarith

end Poincare4D.ActualAlphaDesign
