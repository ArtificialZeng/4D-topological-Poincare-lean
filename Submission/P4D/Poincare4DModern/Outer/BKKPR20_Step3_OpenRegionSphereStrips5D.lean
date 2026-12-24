import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_OpenRegionPointMoves5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_AnnularGuidedStrips5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite-incident regular sphere strips lying in an arbitrary proper open
connected region of each sphere. The excluded closed regions can contain
entire Whitney collars, not merely individual points. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

theorem exists_pairwiseDisjoint_arcs_in_openSphereRegion_step3 {m : ℕ}
    {Ω Z : Set SphereS2} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hne : Ω.Nonempty)
    (q₀ : SphereS2) (hq₀ : q₀ ∉ Ω) (hZ : Z.Finite)
    (x : Fin m → Bool → SphereS2) (hx : ∀ k b, x k b ∈ Ω \ Z)
    (hinj : Function.Injective (fun q : Fin m × Bool => x q.1 q.2)) :
    ∃ (n : SphereS2) (Ψ : Euc 2 ≃ₜ Euc 2) (y : Fin m → ℝ) (d : ℝ),
      0 < d ∧ ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ.symm ∧
      (∀ k b, sphereReflectTo n (sphereS2HemispherePlus
        (Ψ (WithLp.toLp 2 ![(if b then (1/4:ℝ) else -(1/4)),y k]))) = (x k b).1) ∧
      (∀ k u, |u 0| ≤ 1/4+d → |u 1-y k| ≤ d →
        (⟨sphereReflectTo n (sphereS2HemispherePlus (Ψ u)),
          sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) ∈ Ω \ Z) ∧
      (∀ k l, k ≠ l → 2*d < |y k-y l|) := by
  classical
  let n : SphereS2 := ⟨-q₀.1, by
    rw [mem_sphere_zero_iff_norm,norm_neg]; exact mem_sphere_zero_iff_norm.mp q₀.2⟩
  let f : Euc 2 → SphereS2 := fun u => ⟨sphereReflectTo n (sphereS2HemispherePlus u),
    sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
  let g : SphereS2 → Euc 2 := fun y => sphereUPlusVec (sphereReflectTo n y.1)
  have hleft (u : Euc 2) : g (f u) = u := by
    change sphereUPlusVec (sphereReflectTo n (sphereReflectTo n (sphereS2HemispherePlus u))) = u
    rw [sphereReflectTo_involutive,sphereUPlusVec_hemispherePlus]
  have hgt (y : SphereS2) (hy : y ∈ Ω) : -(1:ℝ) < (sphereReflectTo n y.1) 2 :=
    sphereReflectTo_coord2_gt_neg_one (p:=n) (y:=y) (fun he => hq₀ (by
      have hyq : y=q₀ := Subtype.ext (by simpa [n] using he)
      exact hyq ▸ hy))
  have hright (y : SphereS2) (hy : y ∈ Ω) : f (g y) = y := by
    apply Subtype.ext
    let z : SphereS2 := ⟨sphereReflectTo n y.1,sphereReflectTo_mem_sphere _ y.2⟩
    change sphereReflectTo n (sphereS2HemispherePlus (sphereUPlusVec z.1)) = y.1
    rw [sphereUPlusVec_eq_sphereUPlus z, sphereS2HemispherePlus_uPlus (hgt y hy),
      sphereReflectTo_involutive]
  have hf : Continuous f := ((continuous_sphereReflectTo n).comp
    contDiff_sphereS2HemispherePlus.continuous).subtype_mk _
  have hg : ContinuousOn g Ω := sphereUPlusVec_contDiffOn.continuousOn.comp
    ((continuous_sphereReflectTo n).comp continuous_subtype_val).continuousOn (by
      intro y hy
      change 1 + (sphereReflectTo n y.1) 2 ≠ 0
      linarith [hgt y hy])
  let U := f ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage hf
  have hEq : g '' Ω = U := by
    ext u;constructor
    · rintro ⟨y,hy,rfl⟩; change f (g y) ∈ Ω; rwa [hright y hy]
    · intro hu; exact ⟨f u,hu,hleft u⟩
  have hUc : IsPreconnected U := hEq ▸ hc.image g hg
  have hUn : U.Nonempty := hEq ▸ hne.image g
  let F := g '' (Z ∩ Ω)
  have hF : F.Finite := (hZ.inter_of_left _).image _
  let x' : Fin m → Bool → Euc 2 := fun k b => g (x k b)
  have hx' (k : Fin m) (b : Bool) : x' k b ∈ U \ F := by
    refine ⟨?_,?_⟩
    · change f (g (x k b)) ∈ Ω
      rw [hright _ (hx k b).1]; exact (hx k b).1
    · rintro ⟨z,hz,he⟩
      have hzx := (hright z hz.2).symm.trans ((congrArg f he).trans (hright _ (hx k b).1))
      exact (hx k b).2 (hzx ▸ hz.1)
  have hinj' : Function.Injective (fun q : Fin m × Bool => x' q.1 q.2) := by
    intro p q he
    apply hinj
    exact (hright _ (hx p.1 p.2).1).symm.trans ((congrArg f he).trans (hright _ (hx q.1 q.2).1))
  obtain ⟨Ψ,y,d,hd,hΨ,hΨ',hpt,hrect,hsep⟩ :=
    exists_pairwiseDisjoint_arcs_in_openRegion_step3 hU hUc hUn hF x' hx' hinj'
  refine ⟨n,Ψ,y,d,hd,hΨ,hΨ',?_,?_,hsep⟩
  · intro k b
    exact congrArg Subtype.val ((congrArg f (hpt k b)).trans (hright _ (hx k b).1))
  · intro k u hu0 hu1
    obtain ⟨hmem,hbad⟩ := hrect k u hu0 hu1
    refine ⟨hmem,?_⟩
    intro hz
    exact hbad ⟨f (Ψ u),⟨hz,hmem⟩,hleft _⟩

theorem exists_step3_sphereArcStrips_openRegion_4d {ι χ : Type}
    (pair : χ → ι) (x : χ → Bool → SphereS2) (Ω Z : ι → Set SphereS2)
    (hfin : ∀ i, {k : χ | pair k=i}.Finite)
    (hinj : Function.Injective (fun q : χ × Bool => (pair q.1,x q.1 q.2)))
    (hx : ∀ k b, x k b ∈ Ω (pair k) \ Z (pair k))
    (hΩo : ∀ i, IsOpen (Ω i)) (hΩc : ∀ i, IsPreconnected (Ω i))
    (hΩn : ∀ i, (Ω i).Nonempty) (hΩproper : ∀ i, (Ω i)ᶜ.Nonempty)
    (hZ : ∀ i, (Z i).Finite) :
    Nonempty (Step3SphereArcStrips5D pair x (fun i => (Ω i)ᶜ ∪ Z i)) := by
  classical
  have hs (i : ι) : ∃ (n : SphereS2) (Ψ : Euc 2 ≃ₜ Euc 2)
      (y : {k : χ // pair k=i} → ℝ) (d : ℝ),
      0<d ∧ ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ.symm ∧
      (∀ k b, sphereReflectTo n (sphereS2HemispherePlus
        (Ψ (WithLp.toLp 2 ![(if b then (1/4:ℝ) else -(1/4)),y k]))) = (x k.1 b).1) ∧
      (∀ k u, |u 0|≤1/4+d → |u 1-y k|≤d →
        (⟨sphereReflectTo n (sphereS2HemispherePlus (Ψ u)),
          sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) ∈ Ω i \ Z i) ∧
      ∀ k l, k≠l → 2 * d < |y k-y l| := by
    letI : Finite {k : χ // pair k=i} := (hfin i).to_subtype
    letI : Fintype {k : χ // pair k=i} := Fintype.ofFinite _
    let m := Fintype.card {k : χ // pair k=i}
    let e : Fin m ≃ {k : χ // pair k=i} := (Fintype.equivFin _).symm
    obtain ⟨q₀,hq₀⟩ := hΩproper i
    have hxi (k : Fin m) (b : Bool) : x (e k).1 b ∈ Ω i \ Z i := by
      simpa [(e k).2] using hx (e k).1 b
    have hinji : Function.Injective (fun q : Fin m × Bool => x (e q.1).1 q.2) := by
      intro p q h
      have he : ((e p.1).1,p.2) = ((e q.1).1,q.2) := hinj (Prod.ext ((e p.1).2.trans (e q.1).2.symm) h)
      have hpq : p.1 = q.1 := e.injective (Subtype.ext (congrArg Prod.fst he))
      have hb : p.2 = q.2 := congrArg (fun v : χ × Bool => v.2) he
      exact Prod.ext hpq hb
    obtain ⟨n,Ψ,y,d,hd,hΨ,hΨ',hpt,hrect,hsep⟩ :=
      exists_pairwiseDisjoint_arcs_in_openSphereRegion_step3 (hΩo i) (hΩc i) (hΩn i) q₀ hq₀ (hZ i)
        (fun k => x (e k).1) hxi hinji
    refine ⟨n,Ψ,y ∘ e.symm,d,hd,hΨ,hΨ',?_,?_,?_⟩
    · intro k b; simpa only [Function.comp_apply,e.apply_symm_apply] using hpt (e.symm k) b
    · intro k u hu0 hu1; exact hrect (e.symm k) u hu0 hu1
    · intro k l h; exact hsep (e.symm k) (e.symm l) (fun he => h (e.symm.injective he))
  choose n Ψ y d hd hΨ hΨ' hpt hrect hsep using hs
  let height : χ → ℝ := fun k => y (pair k) ⟨k,rfl⟩
  refine ⟨{ north := n
            radius := fun _ => 1
            radius_pos := fun _ => zero_lt_one
            map := Ψ
            map_cd := hΨ
            map_inv_cd := hΨ'
            height := height
            margin := d
            margin_pos := hd
            endpoint := ?_
            rect_avoid := ?_
            separate := ?_ }⟩
  · intro k b; simpa only [one_smul] using hpt (pair k) ⟨k,rfl⟩ b
  · intro k u hu0 hu1
    have hu := hrect (pair k) ⟨k,rfl⟩ u hu0 hu1
    rw [one_smul]
    rintro (h|h); exact h hu.1; exact hu.2 h
  · intro k l hne hkl
    have hheight : ∀ i l (h : pair l=i), height l = y i ⟨l,h⟩ := by
      intro i l h;subst i;rfl
    rw [hheight (pair k) l hkl.symm]
    exact hsep (pair k) ⟨k,rfl⟩ ⟨l,hkl.symm⟩ (fun h => hne (congrArg Subtype.val h))

section GuideRegion
variable {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {r : M → HalfLine} {δ : ControlRadius} {ι χ : Type}
  (S : AnnularSphereCollarDualSystem r δ ι χ)

/-- The actual sphere domain in which a guide arc misses other original
spheres and all closed (small) collars. -/
def step3GuideRegion (i : ι) : Set SphereS2 :=
    (S.sph i).core ⁻¹' (((⋃ j ∈ ({j : ι | j ≠ i} : Set ι),Set.range (S.sph j).core) ∪ S.ObsCol)ᶜ)

lemma step3GuideRegion_isOpen (i : ι) : IsOpen (step3GuideRegion S i) := by
  classical
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hother : IsClosed (⋃ j ∈ ({j : ι | j ≠ i} : Set ι), Set.range (S.sph j).core) := by
    have h := (S.sph_lf.comp_injective (g := (Subtype.val : {j : ι // j ≠ i} → ι))
      Subtype.val_injective).isClosed_iUnion (fun j => (isCompact_range (S.sph j.1).core.continuous).isClosed)
    rw [iUnion_subtype] at h
    exact h
  exact (hother.union S.isClosed_ObsCol).isOpen_compl.preimage (S.sph i).core.continuous

lemma step3GuideRegion_isPathConnected (i : ι) (hne : (step3GuideRegion S i).Nonempty) :
    IsPathConnected (step3GuideRegion S i) := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨α,hα0,hα1,hα⟩ := S.path_to_dual i x hx
  have hbase : S.s_dual i ∈ step3GuideRegion S i := hα1 ▸ hα 1
  refine ⟨S.s_dual i,hbase,?_⟩
  intro y hy
  obtain ⟨β,hβ0,hβ1,hβ⟩ := S.path_to_dual i y hy
  have hpath : JoinedIn (step3GuideRegion S i) y (S.s_dual i) :=
    ⟨{toContinuousMap:=β,source':=hβ0,target':=hβ1},hβ⟩
  exact hpath.symm

/-- Finite disjoint strip choices directly in the closed-collar complements
of the sphere system. Extra finite point exclusions may be imposed. -/
theorem exists_step3_sphereArcStrips_guideRegion_4d
    {κ : Type} (pair : κ → ι) (x : κ → Bool → SphereS2) (Z : ι → Set SphereS2)
    (hfin : ∀ i, {k : κ | pair k=i}.Finite)
    (hinj : Function.Injective (fun q : κ × Bool => (pair q.1,x q.1 q.2)))
    (hx : ∀ k b, x k b ∈ step3GuideRegion S (pair k) \ Z (pair k))
    (hne : ∀ i, (step3GuideRegion S i).Nonempty)
    (hproper : ∀ i, (step3GuideRegion S i)ᶜ.Nonempty)
    (hZ : ∀ i, (Z i).Finite) :
    Nonempty (Step3SphereArcStrips5D pair x (fun i => (step3GuideRegion S i)ᶜ ∪ Z i)) :=
  exists_step3_sphereArcStrips_openRegion_4d pair x (step3GuideRegion S) Z hfin hinj hx
    (step3GuideRegion_isOpen S) (fun i => (step3GuideRegion_isPathConnected S i (hne i)).isConnected.2)
    hne hproper hZ

end GuideRegion

#print axioms exists_step3_sphereArcStrips_openRegion_4d
end Poincare4DModern.Outer
