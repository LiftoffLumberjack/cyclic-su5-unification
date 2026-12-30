import SharpTop
import Exceptions
import ChargeIndex
import Orders
import Reduction
import Criterion
import Partition
import PairCounts
import Lifts
import Totals
import Delay
import Existence
import Flux
import WDirect
import DirectTotal
import Strict
import RSelection
import Benchmarks
import Breaking
import YukawaParity
import Bound
import Twelve
import Small

/- Dependency check for the public lemmas in this package. -/
#print axioms SuperSymmetry.SU5.ChargeSpectrum.reachesZero
#print axioms SuperSymmetry.SU5.ChargeSpectrum.reachStep
#print axioms SuperSymmetry.SU5.ChargeSpectrum.reachAdd
#print axioms SuperSymmetry.SU5.ChargeSpectrum.reachNsmul
#print axioms SuperSymmetry.SU5.ChargeSpectrum.gcd_mem
#print axioms SuperSymmetry.SU5.ChargeSpectrum.index_mem
#print axioms SuperSymmetry.SU5.ChargeSpectrum.reduce_zero
#print axioms SuperSymmetry.SU5.ChargeSpectrum.reaches_iff
#print axioms SuperSymmetry.SU5.ChargeSpectrum.anyLevel_iff
#print axioms SuperSymmetry.SU5.ChargeSpectrum.term_iff
#print axioms SuperSymmetry.SU5.ChargeSpectrum.dvd_yukawaGCD_iff
#print axioms SuperSymmetry.SU5.ChargeSpectrum.neutralPair_iff
#print axioms SuperSymmetry.SU5.ChargeSpectrum.reducedPair_exists_iff
#print axioms SuperSymmetry.SU5.ChargeSpectrum.reducedPair_inj
#print axioms SuperSymmetry.SU5.ChargeSpectrum.pairTests
#print axioms SuperSymmetry.SU5.ChargeSpectrum.pairK
#print axioms SuperSymmetry.SU5.ChargeSpectrum.pairW
#print axioms SuperSymmetry.SU5.ChargeSpectrum.protected_iff
#print axioms SuperSymmetry.SU5.ChargeSpectrum.weinberg_iff
#print axioms SuperSymmetry.SU5.ChargeSpectrum.allOrders
#print axioms SuperSymmetry.SU5.ChargeSpectrum.mem_records
#print axioms SuperSymmetry.SU5.ChargeSpectrum.gcd_dvd_size
#print axioms SuperSymmetry.SU5.ChargeSpectrum.split_one
#print axioms SuperSymmetry.SU5.ChargeSpectrum.assemble
#print axioms CyclicPairCounts.card_killed
#print axioms CyclicPairCounts.card_goodPairs
#print axioms CyclicPairCounts.card_weinbergPairs
#print axioms CyclicPairCounts.goodPairs_nonempty
#print axioms CyclicPairCounts.weinbergPairs_nonempty
#print axioms SuperSymmetry.SU5.ChargeSpectrum.residueFiber_card
#print axioms SuperSymmetry.SU5.ChargeSpectrum.higgsFiber_card
#print axioms SuperSymmetry.SU5.ChargeSpectrum.matterFiber_card
#print axioms SuperSymmetry.SU5.ChargeSpectrum.mem_liftBlock
#print axioms SuperSymmetry.SU5.ChargeSpectrum.card_liftBlock
#print axioms SuperSymmetry.SU5.ChargeSpectrum.reduceCharge_comp
#print axioms SuperSymmetry.SU5.ChargeSpectrum.map_reducedPair
#print axioms SuperSymmetry.SU5.ChargeSpectrum.pair_disjoint
#print axioms SuperSymmetry.SU5.ChargeSpectrum.refine_liftBlock
#print axioms SuperSymmetry.SU5.ChargeSpectrum.refined_lifts_card
#print axioms SuperSymmetry.SU5.ChargeSpectrum.moebius_divisor_filter
#print axioms SuperSymmetry.SU5.ChargeSpectrum.moebius_card_filter
#print axioms SuperSymmetry.SU5.ChargeSpectrum.liftBlock_index
#print axioms SuperSymmetry.SU5.ChargeSpectrum.indexRatio
#print axioms SuperSymmetry.SU5.ChargeSpectrum.lift_card_sum
#print axioms SuperSymmetry.SU5.ChargeSpectrum.refined_lifts_card_int
#print axioms SuperSymmetry.SU5.ChargeSpectrum.card_exactLifts
#print axioms SuperSymmetry.SU5.ChargeSpectrum.ordinary_piece
#print axioms SuperSymmetry.SU5.ChargeSpectrum.count_protected
#print axioms SuperSymmetry.SU5.ChargeSpectrum.count_reachable
#print axioms SuperSymmetry.SU5.ChargeSpectrum.protected_twelve
#print axioms SuperSymmetry.SU5.ChargeSpectrum.reachable_twelve
#print axioms CyclicDelay.single_sources
#print axioms CyclicDelay.single_targets
#print axioms CyclicDelay.single_direct
#print axioms CyclicDelay.mem_steps
#print axioms CyclicDelay.danger_steps
#print axioms CyclicDelay.delay_iff
#print axioms CyclicDelay.delay_direct
#print axioms CyclicDelay.no_uniform_cutoff
#print axioms CyclicDelay.mem_four
#print axioms CyclicDelay.twelve_passes
#print axioms CyclicDelay.twelve_fails
#print axioms CyclicDelay.witness_all
#print axioms CyclicDelay.exists_four_iff
#print axioms CyclicDelay.exists_all_iff
#print axioms SuperSymmetry.SU5.ChargeSpectrum.flux_sum_zero
#print axioms SuperSymmetry.SU5.ChargeSpectrum.flux_projects
#print axioms SuperSymmetry.SU5.ChargeSpectrum.subgroup_mu_iff_W1
#print axioms SuperSymmetry.SU5.ChargeSpectrum.mu_iff_W1
#print axioms SuperSymmetry.SU5.ChargeSpectrum.flux_obstruction
#print axioms SuperSymmetry.SU5.ChargeSpectrum.pair_lifts_W3
#print axioms SuperSymmetry.SU5.ChargeSpectrum.modelA_integer
#print axioms SuperSymmetry.SU5.ChargeSpectrum.modelA_cyclic
#print axioms SuperSymmetry.SU5.ChargeSpectrum.modelA_reduction
#print axioms SuperSymmetry.SU5.ChargeSpectrum.modelA_flux
#print axioms SuperSymmetry.SU5.ChargeSpectrum.modelA_all_orders
#print axioms SuperSymmetry.SU5.ChargeSpectrum.reflection_count
#print axioms SuperSymmetry.SU5.ChargeSpectrum.directBlock_card
#print axioms SuperSymmetry.SU5.ChargeSpectrum.refined_direct_count
#print axioms SuperSymmetry.SU5.ChargeSpectrum.card_exactDirectLifts
#print axioms SuperSymmetry.SU5.ChargeSpectrum.direct_implies_reachable
#print axioms SuperSymmetry.SU5.ChargeSpectrum.count_direct
#print axioms SuperSymmetry.SU5.ChargeSpectrum.direct_twelve
#print axioms SuperSymmetry.SU5.ChargeSpectrum.positive_directFactor
#print axioms SuperSymmetry.SU5.ChargeSpectrum.lt_liftFactor
#print axioms SuperSymmetry.SU5.ChargeSpectrum.strict_gap_iff
#print axioms SuperSymmetry.SU5.ChargeSpectrum.direct_nonempty
#print axioms SuperSymmetry.SU5.ChargeSpectrum.reachable_nonempty
#print axioms RSelection.source_correct
#print axioms RSelection.projected_test
#print axioms RSelection.projected_k
#print axioms RSelection.projected_weinberg
#print axioms RSelection.projection
#print axioms RSelection.criterion
#print axioms RSelection.weinberg
#print axioms RSelection.zero_shift
#print axioms RSelection.projected_iff
#print axioms RSelection.passes_iff
#print axioms RSelection.tableOne
#print axioms RSelection.tableTwo
#print axioms RSelection.first_W1
#print axioms RSelection.mu_test
#print axioms RSelection.first_mu
#print axioms RSelection.extra_factor
#print axioms RSelection.quoted_benchmarks
#print axioms RSelection.Parity.necessary
#print axioms RSelection.Parity.no_matching
#print axioms RSelection.Parity.two_entries
#print axioms RSelection.Parity.up_diagonal
#print axioms RSelection.Parity.universal_R
#print axioms SuperSymmetry.SU5.ChargeSpectrum.reaches_iff_bound
#print axioms SuperSymmetry.SU5.ChargeSpectrum.reaches_iff_n_sub_one
#print axioms SuperSymmetry.SU5.ChargeSpectrum.anyLevel_iff_bound
#print axioms SuperSymmetry.SU5.ChargeSpectrum.protected_iff_bound
#print axioms SuperSymmetry.SU5.ChargeSpectrum.mu_bound_sharp
#print axioms CyclicDelay.count
#print axioms CyclicDelay.no_extra_F
#print axioms CyclicDelay.no_extra_T
#print axioms CyclicDelay.exact_rows
#print axioms CyclicDelay.split_twelve
#print axioms CyclicDelay.disjoint_twelve
#print axioms CyclicDelay.count_four_twelve
#print axioms CyclicDelay.count_delayed_twelve
#print axioms CyclicDelay.Small.agree_below_twelve
#print axioms CyclicDelay.Report.top_subset
#print axioms CyclicDelay.Report.top_count
#print axioms CyclicDelay.Report.direct_split
#print axioms CyclicDelay.Report.arbitrary_with_top

#print axioms Cut.zero
#print axioms Cut.step
#print axioms Cut.mono
#print axioms Cut.one
#print axioms Cut.times
#print axioms Cut.hit
#print axioms Cut.stable
#print axioms Cut.more
#print axioms Cut.grow
#print axioms Cut.pair
#print axioms Cut.choosePair
#print axioms Cut.Safe.sep
#print axioms Cut.forced
#print axioms Cut.oneSide
#print axioms Cut.uniqueS
#print axioms Cut.uniqueY
#print axioms Cut.three
#print axioms Cut.four
#print axioms Cut.narrow
#print axioms Cut.atZero
#print axioms Cut.cut_props
#print axioms Cut.oddDouble
#print axioms Cut.collision
#print axioms Cut.shape
#print axioms Cut.fullOfRich
#print axioms Cut.coefficient
#print axioms Cut.reachDouble
#print axioms Cut.coord
#print axioms Cut.outside
#print axioms Cut.doubleImpossible
#print axioms Cut.centeredImpossible
#print axioms Cut.arithmetic
#print axioms Cut.lineImpossible
#print axioms Cut.lineRep
#print axioms Cut.indexTwo
#print axioms Cut.properImpossible
#print axioms Cut.upper
#print axioms Cut.parameter
#print axioms Cut.distinct
#print axioms Cut.apart
#print axioms Cut.exampleAt
#print axioms Cut.attain
#print axioms Cut.sharp_cutoff
#print axioms Cut.greatest
#print axioms Cut.sharp_maximum
#print axioms Cut.sharp_kahler
#print axioms Cut.topExample
#print axioms Cut.solveFive
#print axioms Cut.topOdd
#print axioms Cut.topEven
#print axioms Cut.sharp_top
