import NormalCrossingMeridians
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! Actual regular and double-point coordinate charts give the arbitrarily
small neighborhoods needed for the compact-loop complement argument. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology

namespace Poincare4D.ComplementMeridians.NormalChartBasis
open CoreReembedding.NormalCrossingMeridians

abbrev Ambient := ℂ × ℂ

def sheets (crossing : Bool) : Set Ambient :=
  if crossing then {p | p.1 = 0 ∨ p.2 = 0} else {p | p.2 = 0}

theorem local_complement_pathConnected {r : ℝ} (hr : 0 < r) (crossing : Bool) :
    IsPathConnected (ball (0 : Ambient) r \ sheets crossing) := by
  let : ContractibleSpace (Radius r) := (convex_Ioo (0 : ℝ) r).contractibleSpace
    ⟨r / 2, by constructor <;> linarith⟩
  let : PathConnectedSpace (PuncturedDisk r) := (coordinates r).symm.pathConnectedSpace
  cases crossing with
  | false =>
      let : ContractibleSpace (ball (0 : ℂ) r) := (convex_ball (0 : ℂ) r).contractibleSpace
        ⟨0, mem_ball_self hr⟩
      let f : ball (0 : ℂ) r × PuncturedDisk r → Ambient :=
        fun p => (p.1.val, p.2.val.val)
      have hc : Continuous f := by fun_prop
      have he : range f = ball (0 : Ambient) r \ sheets false := by
        ext p
        constructor
        · rintro ⟨q, rfl⟩
          exact ⟨by simpa only [f, mem_ball_zero_iff, Prod.norm_mk, max_lt_iff] using
            And.intro (mem_ball_zero_iff.mp q.1.property) (mem_ball_zero_iff.mp q.2.val.property),
            q.2.property⟩
        · rintro ⟨hp, hn⟩
          have hh := (max_lt_iff.mp (mem_ball_zero_iff.mp hp) : ‖p.1‖ < r ∧ ‖p.2‖ < r)
          exact ⟨(⟨p.1, mem_ball_zero_iff.mpr hh.1⟩,
            ⟨⟨p.2, mem_ball_zero_iff.mpr hh.2⟩, hn⟩), rfl⟩
      rw [← he]
      exact isPathConnected_range hc
  | true =>
      let f : PuncturedDisk r × PuncturedDisk r → Ambient :=
        fun p => (p.1.val.val, p.2.val.val)
      have hc : Continuous f := by fun_prop
      have he : range f = ball (0 : Ambient) r \ sheets true := by
        ext p
        constructor
        · rintro ⟨q, rfl⟩
          refine ⟨?_, ?_⟩
          · simpa only [f, mem_ball_zero_iff, Prod.norm_mk] using
              max_lt_iff.mpr ⟨mem_ball_zero_iff.mp q.1.val.property,
                mem_ball_zero_iff.mp q.2.val.property⟩
          · exact fun h => h.elim q.1.property q.2.property
        · rintro ⟨hp, hn⟩
          have hh := (max_lt_iff.mp (mem_ball_zero_iff.mp hp) : ‖p.1‖ < r ∧ ‖p.2‖ < r)
          have hne : p.1 ≠ 0 ∧ p.2 ≠ 0 := by simpa [sheets] using hn
          exact ⟨(⟨⟨p.1, mem_ball_zero_iff.mpr hh.1⟩, hne.1⟩,
            ⟨⟨p.2, mem_ball_zero_iff.mpr hh.2⟩, hne.2⟩), rfl⟩
      rw [← he]
      exact isPathConnected_range hc

variable {M : Type*} [TopologicalSpace M]

private def imageCoordinates (c : OpenPartialHomeomorph Ambient M)
    (A : Set Ambient) (hA : A ⊆ c.source) : A ≃ₜ c '' A := by
  have hf : IsEmbedding (fun p : A => c p.val) :=
    c.toPartialHomeomorph.isEmbedding_restrict.comp (IsEmbedding.inclusion hA)
  exact hf.toHomeomorph.trans (Homeomorph.setCongr (by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.val, p.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩))

/-- A whole normal-form equation, rather than only the displayed local
sheets, supplies small simply connected charts with connected complements. -/
theorem basis_at (S : Set M) (c : OpenPartialHomeomorph Ambient M)
    (hzero : (0 : Ambient) ∈ c.source) (crossing : Bool)
    (hsheets : ∀ p ∈ c.source, c p ∈ S ↔ p ∈ sheets crossing)
    (W : Set M) (hW : IsOpen W) (hxW : c 0 ∈ W) :
    ∃ V : Set M, IsOpen V ∧ c 0 ∈ V ∧ V ⊆ W ∧
      IsSimplyConnected V ∧ IsPathConnected (Sᶜ ∩ V) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (c.isOpen_inter_preimage hW) 0 ⟨hzero, hxW⟩
  have hsource : ball (0 : Ambient) r ⊆ c.source := fun p hp => (hball hp).1
  let V := c '' ball (0 : Ambient) r
  have hV : IsOpen V := c.isOpen_image_of_subset_source isOpen_ball hsource
  have hVsc : IsSimplyConnected V := by
    let : ContractibleSpace (ball (0 : Ambient) r) := (convex_ball (0 : Ambient) r).contractibleSpace
      ⟨0, mem_ball_self hr⟩
    let : ContractibleSpace V := (imageCoordinates c (ball 0 r) hsource).symm.contractibleSpace
    exact (inferInstance : SimplyConnectedSpace V)
  have hinter : Sᶜ ∩ V = c '' (ball (0 : Ambient) r \ sheets crossing) := by
    ext x
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      exact ⟨p, ⟨hp, fun hn => hx ((hsheets p (hsource hp)).2 hn)⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hn⟩, rfl⟩
      exact ⟨fun hs => hn ((hsheets p (hsource hp)).1 hs), ⟨p, hp, rfl⟩⟩
  refine ⟨V, hV, ⟨0, mem_ball_self hr, rfl⟩, ?_, hVsc, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hball hp).2
  · rw [hinter]
    exact (local_complement_pathConnected hr crossing).image'
      (c.continuousOn.mono (sdiff_subset.trans hsource))

end Poincare4D.ComplementMeridians.NormalChartBasis
