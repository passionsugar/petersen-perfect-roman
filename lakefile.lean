import Lake
open Lake DSL

package petersen

@[default_target]
lean_lib Petersen where
  roots := #[`Persistence, `PeriodicBridge, `WalkBridge, `GraphModel, `FiniteCertificate, `Petersen]
