# PROOF_DAG (lead_h1_analytic_suppliers)

```
frozen HA0a  handleCollarTarget U
   ^ handleCollarTarget_holds_of_compactLevelCollars            (Codex, PROVED)
hcCompactLevelCollarsTarget U                                   (supplier 1, OPEN)
   ^ hcCompactLevelCollarsTarget_of_levelField                  (HA3Collar, PROVED)
ha_levelFieldTarget U                                           (S1-F, FROZEN, OPEN)
   ^ ha_glueLevelFieldTarget U  (S1-G, FROZEN, OPEN; it is the implication S1-L -> S1-F)
ha_localLevelFieldTarget U                                      (S1-L, FROZEN, OPEN)

frozen HA0b  handleTubularTarget U
   ^ handleTubularTarget_of_oneCore                             (Codex, PROVED)
ht_oneCoreTubularTarget U                                       (supplier 2, OPEN)
   ^ ht_oneCoreTubularTarget_of_parts                           (HA4Tube, PROVED)
   |-- ha_flowRegularityTarget U     T1  (FROZEN, OPEN)
   |-- ha_centerChartTarget U        T2a (FROZEN, OPEN)
   |-- ha_radialFieldTarget U        T2b (FROZEN, OPEN)
   |-- ha_shrinkTubeTarget U         T3  (FROZEN, OPEN; uses T1 as hypothesis)
   `-- ha_adaptTubeTarget U          T4  (FROZEN, OPEN; uses T1 as hypothesis)
   mixed placement: none (HandleSiteR2.placement_ne_mixed, HA1Mixed, PROVED)

both: handleCollar_and_tubular_of_parts (HA4Tube, PROVED) from the seven open statements.
```

| Module | Lines | Receipt | Exit | Content |
|---|---:|---|---:|---|
| HA1Mixed | 281 | build/HA1Mixed-001.json | 0 | tangent lemmas of `W U`; no mixed site; non-mixed equivalence |
| HA2Statements | 200 | build/HA2Statements-001.json | 0 | frozen records and 8 open `Prop`s (no proofs) |
| HA3Flow | 292 | build/HA3Flow-001.json | 0 | calculus along integral curves, staying time, injectivity kernel, `haIb`/`haIt` smooth |
| HA3Collar | 279 | build/HA3Collar-001.json | 0 | S1-R |
| HA4Tube | 71 | build/HA4Tube-001.json | 0 | assemblies |
| HA5Audit | 110 | build/HA5Audit-002.json | 0 | throwing audit (001 exit 1: my name check hit the upstream conditional `handleTubularTarget_holds`) |

Worker order: S1-L and S1-G (independent of each other, share nothing with supplier 2);
T1 first for supplier 2, then T2a, T2b in parallel, then T3, then T4.
