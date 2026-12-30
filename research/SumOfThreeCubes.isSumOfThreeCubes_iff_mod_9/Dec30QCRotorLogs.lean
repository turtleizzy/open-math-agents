import Dec30QCRotorShift

/-! Density and compensation using two other primes. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


def Base.r (P : Base) (i : I) : ℝ := Real.log (P.p i)

theorem Base.r_pos (P : Base) (i : I) : 0 < P.r i :=
  Real.log_pos (by exact_mod_cast (P.prime i).one_lt)

theorem Base.irr (P : Base) {i j : I} (h : i ≠ j) : Irrational (P.r i / P.r j) := by
  rintro ⟨q,e⟩
  rw [Rat.cast_def] at e
  have eq := (div_eq_div_iff (show (q.den : ℝ) ≠ 0 by exact_mod_cast q.den_nz)
    (P.r_pos j).ne').mp e
  have e' : P.w (ax i q.den) = P.w (ax j q.num) := by
    simpa [Base.r, mul_comm] using eq.symm
  have d := congrFun (P.winj e') i
  simp [ax, Pi.single_apply, h, q.den_nz] at d

theorem Base.combination (P : Base) {i j : I} (h : i ≠ j) {u v : ℝ} (hu : u < v) :
    ∃ m n : ℤ, u < m * P.r i + n * P.r j ∧ m * P.r i + n * P.r j < v := by
  obtain ⟨t,ht,e⟩ := (dense_addSubgroupClosure_pair_iff.mpr (P.irr h)).exists_between hu
  obtain ⟨m,n,rfl⟩ := AddSubgroup.mem_closure_pair.mp ht
  exact ⟨m,n,by simpa [zsmul_eq_mul, Set.mem_Ioo] using e⟩

theorem Base.dense (P : Base) {u v : ℝ} (hu : u < v) :
    ∃ a : G, u < P.w a ∧ P.w a < v := by
  obtain ⟨i,j,_,_,ne⟩ := choices 0
  obtain ⟨m,n,h⟩ := P.combination ne hu
  exact ⟨ax i m + ax j n, by simpa [Base.r] using h⟩

theorem Base.dense_m (P : Base) (hk : 0 < k) {u v : ℝ} (hu : u < v) :
    ∃ a : G, u < P.w (k • a) ∧ P.w (k • a) < v := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨a,h1,h2⟩ := P.dense (div_lt_div_of_pos_right hu kp)
  refine ⟨a, ?_⟩
  rw [map_nsmul, nsmul_eq_mul, mul_comm]
  exact ⟨(div_lt_iff₀ kp).mp h1, (lt_div_iff₀ kp).mp h2⟩

#print axioms Base.dense_m

end
end Rotor

end ThreeCubesResearch.QC
