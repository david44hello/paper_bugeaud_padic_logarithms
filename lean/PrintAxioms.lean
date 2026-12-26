-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BugeaudPadicLogs

/-! Axiom dependency check for all four compared main results. -/

#check @BugeaudPadicLogs.thm_padic_lattice
#print axioms BugeaudPadicLogs.thm_padic_lattice

#check @BugeaudPadicLogs.thm_bugeaud
#print axioms BugeaudPadicLogs.thm_bugeaud

#check @BugeaudPadicLogs.thm_complex
#print axioms BugeaudPadicLogs.thm_complex

#check @BugeaudPadicLogs.cor_diophantine
#print axioms BugeaudPadicLogs.cor_diophantine
