import WitnessPrefix500Batched
import OMAReductions.R_oeis_a399669_R4

namespace A399669.FiniteWitness

theorem catalogueFinite : OMA.R_oeis_a399669_R4.H1 := witnesses_100000105

theorem catalogue_of_large_tail (h : OMA.R_oeis_a399669_R4.H2) :
    type_of% @OMA.S_oeis_a399669.main := OMA.R_oeis_a399669_R4.main catalogueFinite h

end A399669.FiniteWitness

#print axioms A399669.FiniteWitness.catalogueFinite
#print axioms A399669.FiniteWitness.catalogue_of_large_tail
