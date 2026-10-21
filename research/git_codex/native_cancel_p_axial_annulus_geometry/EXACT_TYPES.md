# Exact typed producer

```lean
Poincare4D.NativeRelativeCriticalSwap.PAxialAnnulusGeometry.nativePAxialAnnulusGeometryTarget_holds :
  nativePAxialAnnulusGeometryTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
```

`source/NativePAxialAnnulusGeometryTarget.lean` is the frozen literal target; `build/NativePAxialAnnulusGeometryTarget-001.log` prints its full expanded type and the explicit T2Space binder. For the original D/F/hg/hp/hq/epsilon/chart/gap and SAME C/K it returns:

1. For rhoA<=N and B<=tau^2/4, positive actual axial component, `(1-tau^2/4)*N<=axial`, its squared bound, and `perpSq<=N^2*(2*(tau^2/4))`.
2. In the actual closed radial annulus [rhoA,rhoB] with the same normalized small B, literal `beta_p=1`, actual point in `k.middle.orientedTube`, and actual `norm(k.middle.zeta point)<K.deltaPrime`.
3. For ANY SAME chosen rhoS with rhoA<=rhoS<rhoB and the existing cutoff bound `forall z,N(z)<=rhoS -> 9/10<=psi_p(z)`, every small-B point of N=rhoS has `0<dot y (PChartFlowRates.actualPVelocity k y)`.

Here `B` is literally `CancelModel.axialDefect C.e1 y = 1-axial/N`, and `k` is literally `GoodCancelConsts.parameters C K hg h_epsilon h_chart h_gap`. The target assumes neither NativeGood nor successful beta/tube/positive-dot conclusions. The cutoff control is deliberately universal in rhoS to preserve the actual radius already supplied by the p-inner-angular-exit producer.

Direct public helpers are `of_axialDefect_le`, `beta-p lemma` (Lean name `βp_eq_one_of_axialDefect_le`), `mem_data_tube_of_axialDefect_le`, `annulus_geometry`, `theta_mul_norm_lt_third`, and `inner_sphere_dot_positive`, all in namespace `Poincare4D.NativeRelativeCriticalSwap.PAxialAnnulusGeometry`. Import `NativePAxialAnnulusGeometry` from this scope's objects directory.
