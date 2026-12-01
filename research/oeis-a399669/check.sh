#!/usr/bin/env bash
# Build the residue-class theorems from source using the pinned formal-conjectures project.
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
source "$source_dir/../lean-env.sh"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$formal"
lake build FormalConjecturesForMathlib.NumberTheory.PrimeGap
lean_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$lean_path"
mkdir -p "$build/OMAStatements"
cp "$repository/statements/oeis-a399669.lean" "$build/OMAStatements/S_oeis_a399669.lean"
lean -R "$build" -o "$build/OMAStatements/S_oeis_a399669.olean" "$build/OMAStatements/S_oeis_a399669.lean"
mkdir -p "$build/FormalConjectures/ErdosProblems"
lean -R "$formal" -o "$build/FormalConjectures/ErdosProblems/5.olean" "$formal/FormalConjectures/ErdosProblems/5.lean"
mkdir -p "$build/OMAReductions"
cp "$source_dir/oeis-a399669.R3.lean" "$build/OMAReductions/R_oeis_a399669_R3.lean"
lean -j1 -R "$build" -o "$build/OMAReductions/R_oeis_a399669_R3.olean" "$build/OMAReductions/R_oeis_a399669_R3.lean"
for unit in PrimeAbel AbelWindow ScaledAbelWindow WindowCounts APGrowth ScaledGrowth TwoPrimesInEveryClass UnboundedCounts EveryClassCounts ProgressionTheorem NearLinearTheorem ManyIndices StatementCheck PreviousPartitions LogarithmicCounts CompactSupport TauberianCompat WienerIkehara APCountLower WeakPNT LogarithmicTheorem APAsymptotic ShiftedPrimeSieve ShiftedPrimeTheorem PartitionPairs PairLoss PairTriangleGrid PairTriangle PairClasses MeanNewSummands PairResidueProduct PeakCounts PeakAmplification GoldbachPeaks TruncatedOptimalWeights EnergySelbergEuler EnergySelbergSeries EnergySelbergDenominator EnergyCells EnergyPrime EnergyWheel EnergyBox EnergyTriples EnergyAsymptotic EnergySieveBound EnergySieveData EnergyPrimeBox EnergyLocalFactor EnergyGrowth EnergyTheorem PositiveProportion GrowingHistory LongHistory GapSelbergLoss GapSelbergDenominator GapPrimeSieveLocal GapPrimeSieve GapPrimeSieveGrowth GapCriticalHistory GapTypical GapTypicalHistory HistoryScale PrimeRecurrence RecurrencePairs RecurrenceMeanWeights RecurrenceMean RecurrenceAverage WestzynthiusSieve WestzynthiusSurvivors WestzynthiusReserve WestzynthiusCover WestzynthiusGaps WestzynthiusIndex WestzynthiusTheorem RecurrenceLongReturns WestzynthiusStatement TuplePrimeCandidates TupleRootSieveLocal TupleRootSieve TupleDenominator TupleDivisorLoss TupleGrowth GoldbachTupleOffsets GoldbachTupleCounts GoldbachTupleBounds GoldbachTupleConsequences SchnirelmannBasis RichBasisDensity RichAdditiveBasis RichProgressionBasis RichGrowingBasis GoldbachModuloThree ConsecutivePartitions TwinLocalCompatibility; do
  lean -j1 -R "$source_dir" -o "$build/$unit.olean" "$source_dir/$unit.lean" | tee "$build/$unit.log"
done
for theorem in A399669.many_new_after_gap A399669.many_new_summands_source_statement; do
  grep -Fq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/LogarithmicTheorem.log"
done
for theorem in A399669.meanCoefficient_pos A399669.previousMass_asymptotic A399669.source_count_mean; do
  grep -Fq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/MeanNewSummands.log"
done
for theorem in A399669.many_arbitrarily_large_peaks A399669.source_arbitrarily_large_peaks; do
  grep -Fq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/GoldbachPeaks.log"
done
for theorem in A399669.positive_proportion A399669.source_positive_proportion; do
  grep -Fq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/PositiveProportion.log"
done
for theorem in A399669.sublogarithmic_mean A399669.global_history_scale; do
  grep -Fq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/HistoryScale.log"
done
for pair in "RecurrenceAverage A399669.recurrence_average_asymptotic" "WestzynthiusTheorem A399669.Westzynthius.indexed_westzynthius" "RecurrenceLongReturns A399669.three_long_returns" "WestzynthiusStatement A399669.Westzynthius.catalogue_westzynthius"; do
  read -r module theorem <<< "$pair"
  grep -Fq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/$module.log"
done
for theorem in A399669.TupleSieve.all_indices_history_loss A399669.TupleSieve.fixed_history_loss A399669.TupleSieve.source_witness_log_power; do
  grep -Fq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/GoldbachTupleConsequences.log"
done
for pair in "RichProgressionBasis A399669.AdditiveBasis.source_rich_progression_basis" "RichGrowingBasis A399669.AdditiveBasis.growing_rich_progression_basis"; do
  read -r module theorem <<< "$pair"
  grep -Fq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/$module.log"
done

for pair in "TwinLocalCompatibility twin_local_compatibility" "GoldbachModuloThree witness_fails_at_five" "GoldbachModuloThree witness_iff_goldbach" "GoldbachModuloThree witness_of_distinct_classes_five" "ConsecutivePartitions new_in_three_partitions" "ConsecutivePartitions ordinary_le_two_new" "ConsecutivePartitions one_of_two_indices"; do
  read -r mod name <<< "$pair"
  grep -Fq "'A399669.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/$mod.log"
done
