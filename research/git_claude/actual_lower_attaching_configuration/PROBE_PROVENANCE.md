# Probe provenance (LB-1)

Every scratch run is archived in `build/probes/` (`NNN-<stem>.lean` snapshot taken BEFORE the run, plus `.log`). The
runner is `build/probes/probe.py`: the same `lean`/`LEAN_PATH`, no receipts or objects, and a 240 s / 5 GiB
self-watchdog.

| run | file | exit | what it checked / what failed | fix |
|---|---|---|---|---|
| 001 | `LowerAttachingConfigurationTarget` | 0 | frozen statement, first try | — |
| 002 | LA1 (= `LowerAttachingConfiguration`) | 1 | `isClosedEmbedding_adjunctionLower` needs `CompactSpace C₂.scales.cut.face`, i.e. faces of ALL cells at `c₂` | `y₃` is defined instead through the cut's own `unionHomeomorph`, with `unionHomeomorph_lower`; no compactness is needed |
| 003 | LA1 | 1 | the continuity term was unified against the union subtype instead of `lowerSet` | `Continuous.congr fun _ => rfl` |
| 004 | LA1 | 0 | full proof, zero warnings | — |
| 005 | `GateLowerAttachingConfiguration` | 0 | full gate, but peak 5.29 GB, near the 5 GiB builder watchdog | the expanded consumer moved to its own owned module `LowerAttachingConfigurationRetains` |
| 006 | LRet (= `LowerAttachingConfigurationRetains`) | 0 | expanded consumer alone, 4.81 GB | — |
| 007 | `GateLowerAttachingConfiguration` | 0 | 4.91 GB. A named `gate_lowerAttachingConfiguration` was added so that the owned audit covers the gate module | — |

Official receipts (`build/`), all exit 0 with zero warnings:
- `LowerAttachingConfigurationTarget-001`, `LowerAttachingConfigurationRaw-001` (frozen, freeze `a8267d87b`);
- `LowerAttachingConfiguration-001`, `LowerAttachingConfigurationRetains-001`, `GateLowerAttachingConfiguration-001`.
