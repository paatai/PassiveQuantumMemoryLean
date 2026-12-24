import SharedBath

/-! Prints the main theorem and the axioms that it and the checks on the definitions use. -/

open SharedBath

#check @uniform_storage
#print axioms uniform_storage

#print axioms exists_logicalFactorization
#print axioms LogicalFactorization.exists_check
#print axioms gibbs_posSemidef
#print axioms trace_gibbs
#print axioms tendsto_gibbs_top
#print axioms isLUB_diamondNorm
