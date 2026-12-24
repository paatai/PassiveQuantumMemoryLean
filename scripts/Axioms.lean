import SharedBath

/-! Prints the four main theorems and the axioms that they and the checks on the definitions use. -/

open SharedBath

#check @uniform_storage
#print axioms uniform_storage

#check @band_observables
#print axioms band_observables

#check @oscillator_storage
#print axioms oscillator_storage

#check @product_state_failure
#print axioms product_state_failure

#print axioms uniform_storage_of_cleaners
#print axioms band_observables_of_cleaners
#print axioms oscillator_storage_of_cleaners
#print axioms product_state_failure_of_cleaners
#print axioms cylinderRule_valid
#print axioms starRule_valid
#print axioms existsUnique_isCylinderBase
#print axioms existsUnique_isStarBase
#print axioms exists_logicalFactorization
#print axioms LogicalFactorization.exists_check
#print axioms gibbs_posSemidef
#print axioms trace_gibbs
#print axioms tendsto_gibbs_top
#print axioms isLUB_diamondNorm
#print axioms exists_orderedEigenbasis
#print axioms FieldCoupling.isSelfAdjoint_hamiltonian
#print axioms FieldCoupling.exists_eigenbasis
#print axioms Eigenbasis.summable_gibbsWeight
#print axioms fieldStorageChannel_summable
#print axioms fieldStorageChannel_independent
