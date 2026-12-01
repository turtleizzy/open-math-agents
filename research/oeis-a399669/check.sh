#!/usr/bin/env bash
# Build the residue-class theorems from source using the pinned formal-conjectures project.
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
source "$source_dir/../lean-env.sh"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$formal"
lean_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$lean_path"
mkdir -p "$build/OMAStatements"
cp "$repository/statements/oeis-a399669.lean" "$build/OMAStatements/S_oeis_a399669.lean"
lean -R "$build" -o "$build/OMAStatements/S_oeis_a399669.olean" "$build/OMAStatements/S_oeis_a399669.lean"
for unit in PrimeAbel AbelWindow ScaledAbelWindow WindowCounts APGrowth ScaledGrowth TwoPrimesInEveryClass UnboundedCounts EveryClassCounts ProgressionTheorem NearLinearTheorem ManyIndices StatementCheck PreviousPartitions LogarithmicCounts CompactSupport TauberianCompat WienerIkehara APCountLower WeakPNT LogarithmicTheorem APAsymptotic ShiftedPrimeSieve ShiftedPrimeTheorem PartitionPairs PairLoss PairTriangleGrid PairTriangle PairClasses MeanNewSummands PairResidueProduct PeakCounts PeakAmplification GoldbachPeaks TruncatedOptimalWeights EnergySelbergEuler EnergySelbergSeries EnergySelbergDenominator EnergyCells EnergyPrime EnergyWheel EnergyBox EnergyTriples EnergyAsymptotic EnergySieveBound EnergySieveData EnergyPrimeBox EnergyLocalFactor EnergyGrowth EnergyTheorem PositiveProportion GrowingHistory LongHistory GapSelbergLoss GapSelbergDenominator GapPrimeSieveLocal GapPrimeSieve GapPrimeSieveGrowth GapCriticalHistory GapTypical GapTypicalHistory HistoryScale; do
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
