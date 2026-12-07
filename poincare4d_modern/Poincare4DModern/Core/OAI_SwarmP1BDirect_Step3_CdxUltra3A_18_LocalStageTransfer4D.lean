import Poincare4DModern.Core.OAI_P1C_PositiveStageInsert4D
import OAI.DifferentialTopology.Handles.FramedCaps

/-!
# Local Stage-6 coordinate transfer

A local coordinate change may carry a replacement stage into the old chart
without placing it in the old prescribed parent model disk. Unlike the
convex-ball special case, this transfer separates the local embedding proof
from the frame-loop condition and transports the prescribed outlet disks
whenever their full closed model cores belong to the transition domain.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff

/-- Framing compatibility for exactly the incoming and outgoing circles of
one surface, not for arbitrary obstacle sets. -/
def CdxUltra3ASurfaceFrameOK (f : ambientSelfMap) (t : FramedSurface) : Prop :=
  HasNullFrameLoop (f ∘ t.attachingBoundary.chart) ∧
    ∀ i : t.Outlet, HasNullFrameLoop (f ∘ (t.outgoingBoundary i).chart)

/-- A frame loop stays null when its supporting disk is carried in a local
coordinate domain along with its entire closed model core. -/
theorem cdxUltra3A_localFrame_of_disk
    {f : ambientSelfMap} {U : Set complexTwoSpace} (hf : DiffeoOn f U)
    (g : FramedCircle) (d : ambientSelfMap)
    (hd : DiffeoOn d (zeroSlice closedUnitDisk))
    (hg : SameBoundaryGerm d g.chart)
    (hU : d '' zeroSlice closedUnitDisk ⊆ U) :
    HasNullFrameLoop (f ∘ g.chart) := by
  have hh := hd.join hf (fun x hx => hU ⟨x,hx,rfl⟩)
  have hfr : FramedDisk (f ∘ d) univ := ⟨hh.localDiffeoAt, fun _ _ => trivial⟩
  exact hfr.nullFrameLoop.congrNear (hg.fun_comp f)

/-- A contractible star domain suffices for all loops it contains. -/
theorem cdxUltra3A_localFrame_of_star
    {f : ambientSelfMap} {U : Set complexTwoSpace} {c : complexTwoSpace}
    (hf : DiffeoOn f U) (hc : c ∈ U) (hU : StarConvex ℝ c U)
    (g : FramedCircle) (h : g.support ⊆ U) :
    HasNullFrameLoop (f ∘ g.chart) := by
  have p := homotopicOn_star hU
  exact (hasNullFrameLoop_iff_join g.diffeoOn.localDiffeoAt hf.localDiffeoAt
    ((NullhomotopicIn.to p.swap hc).front g.continuous_circle.continuousOn
      (fun _ _ => h (g.circle_mem_image _)))).mpr g.nullFrameLoop

/-- Map the surface using exactly the local transition map and the frame
compatibility condition. -/
def cdxUltra3A_mapSurfaceLocal
    {f : ambientSelfMap} {U : Set complexTwoSpace} (hf : DiffeoOn f U)
    (t : FramedSurface) (h : t.image ⊆ U) (hF : CdxUltra3ASurfaceFrameOK f t) :
    FramedSurface where
  sites := t.sites
  chart := f ∘ t.chart
  diffeoOn := t.diffeoOn.join hf (by
    intro x hx
    exact h (t.image_eq.symm ▸ mem_image_of_mem _ hx))
  boundaryFraming := hF.1
  twists := t.twists
  smoothTwists := t.smoothTwists
  outletFraming p hp r := hF.2 (⟨p,hp⟩,r)

theorem cdxUltra3A_mapSurfaceLocal_image
    {f : ambientSelfMap} {U : Set complexTwoSpace} (hf : DiffeoOn f U)
    (t : FramedSurface) (h : t.image ⊆ U) (hF : CdxUltra3ASurfaceFrameOK f t) :
    (cdxUltra3A_mapSurfaceLocal hf t h hF).image = f '' t.image :=
  image_comp f t.parametrization t.sites.surface

theorem cdxUltra3A_mapSurfaceLocal_interior
    {f : ambientSelfMap} {U : Set complexTwoSpace} (hf : DiffeoOn f U)
    (t : FramedSurface) (h : t.image ⊆ U) (hF : CdxUltra3ASurfaceFrameOK f t) :
    (cdxUltra3A_mapSurfaceLocal hf t h hF).interiorImage = f '' t.interiorImage := by
  rw [FramedSurface.interiorImage, cdxUltra3A_mapSurfaceLocal_image,
    FramedSurface.interiorImage]
  have b := t.attachingBoundary_subset_image.trans h
  change f '' t.image \ ((f ∘ t.attachingBoundary.chart) '' attachingCircle) = _
  rw [image_comp]
  apply Subset.antisymm
  · rintro z ⟨⟨x,hx,rfl⟩,hz⟩
    exact ⟨x, ⟨hx, fun hc => hz ⟨x,hc,rfl⟩⟩, rfl⟩
  · rintro z ⟨x,⟨hx,hxc⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro ⟨y,hy,eq⟩
    exact hxc (hf.injOn (b hy) (h hx) eq ▸ hy)

private theorem ultra18_disjoint_image
    {f : ambientSelfMap} {U A B : Set complexTwoSpace}
    (hf : InjOn f U) (hA : A ⊆ U) (hB : B ⊆ U)
    (hd : Disjoint A B) : Disjoint (f '' A) (f '' B) := by
  refine disjoint_left.mpr ?_
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
  have he : y = x := hf (hB hy) (hA hx) hxy
  exact disjoint_left.mp hd hx (he ▸ hy)

/-- Compatibility includes only the actual stage body and attached caps. -/
def CdxUltra3AStageFrameOK {m : StageType} (f : ambientSelfMap)
    (r : TowerStage m) : Prop :=
  CdxUltra3ASurfaceFrameOK f r.surface ∧
    ∀ p, m = .partiallyCapped → p ∈ r.surface.sites.sites →
      CdxUltra3ASurfaceFrameOK f (r.cap p)

private def ultra18_mappedCap
    {m : StageType} (r : TowerStage m) {f : ambientSelfMap}
    {U : Set complexTwoSpace} (hf : DiffeoOn f U)
    (h : r.support ⊆ U) (hF : CdxUltra3AStageFrameOK f r)
    (p : ScaledDisk) : FramedSurface := by
  classical
  exact if hp : m = .partiallyCapped ∧ p ∈ r.surface.sites.sites then
    cdxUltra3A_mapSurfaceLocal hf (r.cap p)
      ((r.caps hp.1 hp.2).trans (r.nostrict.trans h)) (hF.2 p hp.1 hp.2)
    else r.cap p

private theorem ultra18_mappedCap_eq
    {m : StageType} (r : TowerStage m) {f : ambientSelfMap}
    {U : Set complexTwoSpace} (hf : DiffeoOn f U)
    (h : r.support ⊆ U) (hF : CdxUltra3AStageFrameOK f r)
    (e : m = .partiallyCapped) {p : ScaledDisk} (hp : p ∈ r.surface.sites.sites) :
    ultra18_mappedCap r hf h hF p = cdxUltra3A_mapSurfaceLocal hf (r.cap p)
      ((r.caps e hp).trans (r.nostrict.trans h)) (hF.2 p e hp) := by
  classical
  simp [ultra18_mappedCap, e, hp]

/-- Map a whole tower stage via a local coordinate transition. No global
ambient diffeomorphism or prescribed private parent room is required. -/
def cdxUltra3A_mapStageLocal
    {m : StageType} (r : TowerStage m) {f : ambientSelfMap}
    {U : Set complexTwoSpace} (hf : DiffeoOn f U)
    (h : r.support ⊆ U) (hF : CdxUltra3AStageFrameOK f r) : TowerStage m where
  surface := cdxUltra3A_mapSurfaceLocal hf r.surface (r.body.trans h) hF.1
  freeFactorUntwisted := r.freeFactorUntwisted
  cap := ultra18_mappedCap r hf h hF
  capsHaveNoSites := by
    intro e p hp
    rw [ultra18_mappedCap_eq r hf h hF e hp]
    exact r.capsHaveNoSites e p hp
  boundaryMatches := by
    intro e p
    rw [ultra18_mappedCap_eq r hf h hF e p.2]
    exact EventuallyEq.fun_comp (r.boundaryMatches e p) f
  disjointCaps := by
    intro e p hp q hq hn
    rw [Function.onFun, ultra18_mappedCap_eq r hf h hF e hp,
      ultra18_mappedCap_eq r hf h hF e hq,
      cdxUltra3A_mapSurfaceLocal_interior, cdxUltra3A_mapSurfaceLocal_interior]
    exact ultra18_disjoint_image hf.injOn
      (sdiff_subset.trans ((r.caps e hp).trans (r.nostrict.trans h)))
      (sdiff_subset.trans ((r.caps e hq).trans (r.nostrict.trans h)))
      (r.disjointCaps e hp hq hn)
  disjointFromSurface := by
    intro e p hp
    rw [ultra18_mappedCap_eq r hf h hF e hp, cdxUltra3A_mapSurfaceLocal_image,
      cdxUltra3A_mapSurfaceLocal_interior]
    exact ultra18_disjoint_image hf.injOn (r.body.trans h)
      (sdiff_subset.trans ((r.caps e hp).trans (r.nostrict.trans h)))
      (r.disjointFromSurface e p hp)

theorem cdxUltra3A_mapStageLocal_interior
    {m : StageType} (r : TowerStage m) {f : ambientSelfMap}
    {U : Set complexTwoSpace} (hf : DiffeoOn f U)
    (h : r.support ⊆ U) (hF : CdxUltra3AStageFrameOK f r) :
    (cdxUltra3A_mapStageLocal r hf h hF).interiorSupport = f '' r.interiorSupport := by
  unfold TowerStage.interiorSupport
  rw [image_union]
  change (cdxUltra3A_mapSurfaceLocal hf r.surface (r.body.trans h) hF.1).interiorImage ∪ _ = _
  rw [cdxUltra3A_mapSurfaceLocal_interior]
  congr 1
  ext z
  constructor
  · rintro ⟨e,p,hp,hz⟩
    change z ∈ (ultra18_mappedCap r hf h hF p).interiorImage at hz
    rw [ultra18_mappedCap_eq r hf h hF e hp, cdxUltra3A_mapSurfaceLocal_interior] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact ⟨x, ⟨e,p,hp,hx⟩, rfl⟩
  · rintro ⟨x,⟨e,p,hp,hx⟩,rfl⟩
    refine ⟨e,p,hp,?_⟩
    change f x ∈ (ultra18_mappedCap r hf h hF p).interiorImage
    rw [ultra18_mappedCap_eq r hf h hF e hp, cdxUltra3A_mapSurfaceLocal_interior]
    exact mem_image_of_mem f hx

theorem cdxUltra3A_mapStageLocal_support
    {m : StageType} (r : TowerStage m) {f : ambientSelfMap}
    {U : Set complexTwoSpace} (hf : DiffeoOn f U)
    (h : r.support ⊆ U) (hF : CdxUltra3AStageFrameOK f r) :
    (cdxUltra3A_mapStageLocal r hf h hF).support = f '' r.support := by
  rw [r.support_eq_union, (cdxUltra3A_mapStageLocal r hf h hF).support_eq_union,
    image_union, cdxUltra3A_mapStageLocal_interior]
  congr 1
  change (f ∘ r.surface.attachingBoundary.chart) '' attachingCircle = _
  exact image_comp f r.surface.attachingBoundary.chart attachingCircle

/-- Trivial transport can replace the disk hypothesis for the incoming
circle and for already capped generators. -/
theorem cdxUltra3A_localFrame_of_trivialBoundary
    {f : ambientSelfMap} {U : Set complexTwoSpace} (hf : DiffeoOn f U)
    (g : FramedCircle) (h : TrivialBoundaryTransport U g.circle) :
    HasNullFrameLoop (f ∘ g.chart) := by
  obtain ⟨d, hd⟩ := h.exists_spanningDisk
  have hn : NullhomotopicIn U g.circle univ := hd.boundary_eq ▸
    NullhomotopicIn.to ((closedUnitDisk_homotopicOn.swap.join hd.continuousOn hd.mapsTo).front
      continuous_subtype_val.continuousOn (fun x _ => circle_mem_closedDisk x)) (hd.mapsTo (by simp))
  exact (hasNullFrameLoop_iff_join g.diffeoOn.localDiffeoAt hf.localDiffeoAt hn).mpr g.nullFrameLoop

/-- The attached first caps already fill the incoming loop and each first
outlet loop; only the *free second outlet* model disks have to lie in the
local chart domain. Their inclusion is sufficient to preserve every frame. -/
theorem cdxUltra3A_stageFrame_of_freeDisks
    (r : TowerStage .partiallyCapped) {f : ambientSelfMap} {U : Set complexTwoSpace}
    (hf : DiffeoOn f U) (h : r.support ⊆ U)
    (D : r.Outlet → ambientSelfMap)
    (hD : ∀ i, DiffeoOn (D i) (zeroSlice closedUnitDisk))
    (hG : ∀ i, SameBoundaryGerm (D i) (r.outletCircle i).chart)
    (hDU : ∀ i, D i '' zeroSlice closedUnitDisk ⊆ U) :
    CdxUltra3AStageFrameOK f r := by
  refine ⟨⟨cdxUltra3A_localFrame_of_trivialBoundary hf _
    (r.trivialBoundaryTransport_of_closed rfl h), ?_⟩, ?_⟩
  · rintro ⟨p, i⟩
    cases i with
    | first =>
      exact cdxUltra3A_localFrame_of_trivialBoundary hf _ (r.cap_trivialBoundaryTransport rfl p h)
    | second =>
      let j : r.Outlet := ⟨(p,.second),Or.inr rfl⟩
      exact cdxUltra3A_localFrame_of_disk hf (r.outletCircle j) (D j) (hD j) (hG j) (hDU j)
  · intro p e hp
    refine ⟨cdxUltra3A_localFrame_of_trivialBoundary hf _
      ((r.cap p).empty_span (r.capsHaveNoSites e p hp) ((r.caps e hp).trans (r.nostrict.trans h))), ?_⟩
    intro i
    exact (((r.cap p).no_ports (r.capsHaveNoSites e p hp)).false i).elim

/-- A local transition carrying both the resolved stage and its free
model disk cores transports the entire Stage-6 packet, including pairwise
disjoint embedded model disks and a fresh source room avoiding any set
excluded by the transition image. -/
theorem cdxUltra3A_transferStage6Local
    (r : TowerStage .partiallyCapped) {f : ambientSelfMap} {U V Z : Set complexTwoSpace}
    (hf : DiffeoOn f U) (h : r.support ⊆ U)
    (hV : IsOpen V) (hVU : V ⊆ U) (hInt : r.interiorSupport ⊆ V)
    (hAvoid : Disjoint (f '' V) Z)
    (D : r.Outlet → ambientSelfMap)
    (hD : ∀ i, DiffeoOn (D i) (zeroSlice closedUnitDisk))
    (hG : ∀ i, SameBoundaryGerm (D i) (r.outletCircle i).chart)
    (hDU : ∀ i, D i '' zeroSlice closedUnitDisk ⊆ U)
    (hDV : ∀ i, D i '' zeroSlice (ball (0 : ℂ) 1) ⊆ V)
    (hDAvoid : ∀ i, Disjoint (D i '' zeroSlice (ball (0 : ℂ) 1)) r.support)
    (hDPw : Pairwise fun i j => Disjoint (D i '' zeroSlice (ball (0 : ℂ) 1))
      (D j '' zeroSlice (ball (0 : ℂ) 1))) :
    ∃ r' : TowerStage .partiallyCapped,
      ∃ D' : r'.Outlet → ambientSelfMap,
        r'.support = f '' r.support ∧
        r'.interiorSupport = f '' r.interiorSupport ∧
        r'.surface.attachingBoundary.chart = f ∘ r.surface.attachingBoundary.chart ∧
        IsOpen (f '' V) ∧ Disjoint (f '' V) Z ∧
        r'.interiorSupport ⊆ f '' V ∧
        (∀ i, DiffeoOn (D' i) (zeroSlice closedUnitDisk)) ∧
        (∀ i, SameBoundaryGerm (D' i) (r'.outletCircle i).chart) ∧
        (∀ i, D' i '' zeroSlice (ball (0 : ℂ) 1) ⊆ f '' V) ∧
        (∀ i, Disjoint (D' i '' zeroSlice (ball (0 : ℂ) 1)) r'.support) ∧
        Pairwise (fun i j => Disjoint (D' i '' zeroSlice (ball (0 : ℂ) 1))
          (D' j '' zeroSlice (ball (0 : ℂ) 1))) := by
  let F := cdxUltra3A_stageFrame_of_freeDisks r hf h D hD hG hDU
  let r' := cdxUltra3A_mapStageLocal r hf h F
  let D' : r'.Outlet → ambientSelfMap := fun i => f ∘ D i
  have hs : r'.support = f '' r.support := cdxUltra3A_mapStageLocal_support r hf h F
  have hi : r'.interiorSupport = f '' r.interiorSupport := cdxUltra3A_mapStageLocal_interior r hf h F
  refine ⟨r',D',hs,hi,rfl,(hf.mono hVU).image hV,hAvoid,hi ▸ image_mono hInt,?_,?_,?_,?_,?_⟩
  · intro i
    exact (hD i).join hf (fun x hx => hDU i ⟨x,hx,rfl⟩)
  · intro i
    exact (hG i).fun_comp f
  · intro i
    change (f ∘ D i) '' _ ⊆ _
    rw [image_comp]
    exact image_mono (hDV i)
  · intro i
    change Disjoint ((f ∘ D i) '' _) r'.support
    rw [image_comp,hs]
    exact ultra18_disjoint_image hf.injOn ((hDV i).trans hVU) h (hDAvoid i)
  · intro i j e
    change Disjoint ((f ∘ D i) '' _) ((f ∘ D j) '' _)
    rw [image_comp,image_comp]
    exact ultra18_disjoint_image hf.injOn ((hDV i).trans hVU) ((hDV j).trans hVU) (hDPw e)

/-- Even if the original free outlet disks are not in the transition
domain, the *stage itself* can be transported. Reframe just the free
second outlets, fixing the full incoming and first-cap germs. The
transported free disks must then be supplied separately. -/
theorem cdxUltra3A_transferStage6_reframe
    (r : TowerStage .partiallyCapped) {f : ambientSelfMap} {U : Set complexTwoSpace}
    (hf : DiffeoOn f U) (h : r.support ⊆ U) :
    ∃ r' : TowerStage .partiallyCapped,
      r'.support = f '' r.support ∧
      r'.interiorSupport = f '' r.interiorSupport ∧
      SameBoundaryGerm r'.surface.attachingBoundary.chart
        (f ∘ r.surface.attachingBoundary.chart) := by
  classical
  let C := r.surface.sites
  let j := f ∘ r.surface.chart
  let A : Set C.Outlet := {i | i.2 = .second}
  have hj : DiffeoOn j C.zeroSection :=
    r.surface.diffeoOn.join hf (fun x hx => h (r.body (r.surface.image_eq.symm ▸ mem_image_of_mem _ hx)))
  obtain ⟨j', hPar⟩ := C.exists_framedParametrization hj A
  have hFirst (p : C.sites) : SameBoundaryGerm
      (j ∘ C.outletChart p.1 .first (r.surface.twists p.1 .first))
      (j' ∘ C.outletChart p.1 .first (r.surface.twists p.1 .first)) :=
    C.relative_outlet_framing (p,.first) (r.surface.smoothTwists p.1 p.2 .first)
      (hPar.fixedElsewhere (p,.first) (by simp [A]))
  have hMain : HasNullFrameLoop (j ∘ C.thickenedBase) :=
    cdxUltra3A_localFrame_of_trivialBoundary hf _ (r.trivialBoundaryTransport_of_closed rfl h)
  let t : FramedSurface := {
    sites := C, chart := j', diffeoOn := hPar.chart
    boundaryFraming := hMain.congrNear hPar.boundary
    twists := r.surface.twists, smoothTwists := r.surface.smoothTwists
    outletFraming := fun p hp i => by
      cases i with
      | first =>
        have hnull : HasNullFrameLoop (j ∘ C.outletChart p .first (r.surface.twists p .first)) :=
          cdxUltra3A_localFrame_of_trivialBoundary hf _ (r.cap_trivialBoundaryTransport rfl ⟨p,hp⟩ h)
        exact hnull.congrNear (hFirst ⟨p,hp⟩)
      | second =>
        have htw : r.surface.twists p .second = 1 :=
          r.freeFactorUntwisted (⟨p,hp⟩,.second) (Or.inr rfl)
        rw [htw]
        exact hPar.twists (⟨p,hp⟩,.second) rfl }
  have hT_image : t.image = f '' r.surface.image := by
    rw [FramedSurface.image_eq, r.surface.image_eq]
    exact hPar.agreesOn.image_eq.symm.trans (image_comp f r.surface.chart C.zeroSection)
  have hCapOK (p : ScaledDisk) (hp : p ∈ C.sites) : CdxUltra3ASurfaceFrameOK f (r.cap p) := by
    refine ⟨cdxUltra3A_localFrame_of_trivialBoundary hf _
      ((r.cap p).empty_span (r.capsHaveNoSites rfl p hp) ((r.caps rfl hp).trans (r.nostrict.trans h))), ?_⟩
    intro i
    exact (((r.cap p).no_ports (r.capsHaveNoSites rfl p hp)).false i).elim
  let Cap (p : ScaledDisk) : FramedSurface := if hp : p ∈ C.sites then
    cdxUltra3A_mapSurfaceLocal hf (r.cap p) ((r.caps rfl hp).trans (r.nostrict.trans h)) (hCapOK p hp)
    else r.cap p
  have hCap (p : ScaledDisk) (hp : p ∈ C.sites) : Cap p =
      cdxUltra3A_mapSurfaceLocal hf (r.cap p) ((r.caps rfl hp).trans (r.nostrict.trans h)) (hCapOK p hp) := by
    simp [Cap, hp]
  let R : TowerStage .partiallyCapped := {
    surface := t
    freeFactorUntwisted := r.freeFactorUntwisted
    cap := Cap
    capsHaveNoSites := by
      intro e p hp; rw [hCap p hp]; exact r.capsHaveNoSites e p hp
    boundaryMatches := by
      intro e p; rw [hCap p p.2]
      exact ((r.boundaryMatches e p).fun_comp f).trans (hFirst p)
    disjointCaps := by
      intro e p hp q hq hn
      rw [Function.onFun, hCap p hp, hCap q hq,
        cdxUltra3A_mapSurfaceLocal_interior, cdxUltra3A_mapSurfaceLocal_interior]
      exact ultra18_disjoint_image hf.injOn
        (sdiff_subset.trans ((r.caps e hp).trans (r.nostrict.trans h)))
        (sdiff_subset.trans ((r.caps e hq).trans (r.nostrict.trans h))) (r.disjointCaps e hp hq hn)
    disjointFromSurface := by
      intro e p hp
      rw [hCap p hp, hT_image, cdxUltra3A_mapSurfaceLocal_interior]
      exact ultra18_disjoint_image hf.injOn (r.body.trans h)
        (sdiff_subset.trans ((r.caps e hp).trans (r.nostrict.trans h))) (r.disjointFromSurface e p hp) }
  have hg : SameBoundaryGerm R.surface.attachingBoundary.chart (f ∘ r.surface.attachingBoundary.chart) :=
    hPar.boundary.symm
  have hs : R.support = f '' r.support := by
    rw [R.support_eq_caps_union rfl, r.support_eq_caps_union rfl, image_union]
    change t.image ∪ (⋃ p ∈ C.sites, (Cap p).image) = _
    rw [hT_image]
    congr 1
    simp only [image_iUnion]
    apply iUnion_congr
    intro p
    apply iUnion_congr
    intro hp
    rw [hCap p hp, cdxUltra3A_mapSurfaceLocal_image]
  refine ⟨R,hs,?_,hg⟩
  rw [R.interiorSupport_eq, r.interiorSupport_eq, hs]
  have hb : R.surface.attachingBoundary.support = f '' r.surface.attachingBoundary.support := by
    rw [FramedCircle.support, hg.image_attachingCircle_eq]
    exact image_comp f r.surface.attachingBoundary.chart attachingCircle
  rw [hb]
  apply Subset.antisymm
  · rintro z ⟨⟨x,hx,rfl⟩,hn⟩
    exact ⟨x,⟨hx,fun he => hn ⟨x,he,rfl⟩⟩,rfl⟩
  · rintro z ⟨x,⟨hx,hn⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro ⟨y,hy,he⟩
    exact hn (hf.injOn (h (r.inlet_subset hy)) (h hx) he ▸ hy)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_localFrame_of_disk
#print axioms Poincare4DModern.Core.cdxUltra3A_localFrame_of_star
#print axioms Poincare4DModern.Core.cdxUltra3A_mapStageLocal
#print axioms Poincare4DModern.Core.cdxUltra3A_mapStageLocal_interior
#print axioms Poincare4DModern.Core.cdxUltra3A_mapStageLocal_support

#print axioms Poincare4DModern.Core.cdxUltra3A_localFrame_of_trivialBoundary
#print axioms Poincare4DModern.Core.cdxUltra3A_stageFrame_of_freeDisks
#print axioms Poincare4DModern.Core.cdxUltra3A_transferStage6Local

#print axioms Poincare4DModern.Core.cdxUltra3A_transferStage6_reframe
