import Dec30NXCommonWidth

/-! One more column preserves sparsity when powered by its universal exponent. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {ι : Type*} [Fintype ι] {U V : ι → Eis} {p r : ℕ} {n : ℤ}

def threshold (n : ℤ) (r : ℕ) : ℕ := max (max 4 n.natAbs) (Step.cutoff r (3*r))

def scale (n : ℤ) (d : ℕ → ℕ) (r : ℕ) : ℕ :=
  period (threshold n (volume d (r+1)+1))

theorem scale_pos (n : ℤ) (d : ℕ → ℕ) (r : ℕ) : 0<scale n d r := period_pos _

theorem scale_neg (n : ℤ) : scale (-n)=scale n := by
  funext d r
  simp [scale,threshold]

theorem sparse_one (n : ℤ) : Sparse n (fun _ : ι => 1) :=
  fun _ _ _ => .inl (fun _ => EqE.refl _ _)

theorem extend (s : Sparse n U)
    (t : ∀ p : ℕ, [Fact p.Prime] → p≤threshold n r →
      (∀ i, IsCoprime (V i).norm (p:ℤ)) → ∀ i, EqE ((p:ℤ)^12) 1 (V i))
    (v : width (fun i => (U i*V i).norm)+1≤r) (nz : n≠0) :
    Sparse n (fun i => U i*V i) := by
  intro p hp a
  simp only [map_mul] at a
  by_cases y : p≤threshold n r
  · have j := t p y (fun i => (a i).of_mul_left_right)
    rcases s p (fun i => (a i).of_mul_left_left) with c|⟨u,a',g,w,b⟩
    · exact .inl (fun i => by simpa using (c i).mul (j i))
    have f : shifts (fun i => U i*V i) p=shifts U p := by
      have c (i) : ((U i).norm:ZMod p)=((U i*V i).norm:ZMod p) := by
        rw [ZMod.intCast_eq_intCast_iff]
        simpa using (((j i).mul_left (U i)).of_dvd (dvd_pow_self _ (by decide))).norm
      unfold shifts
      simp_rw [←c]
    exact .inr ⟨u,a',g,by rw [f];exact w,b⟩
  unfold threshold at y
  have h : ¬(p:ℤ)∣n := by
    intro l
    have j := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natCast_dvd.mp l)
    omega
  exact .inr ⟨by omega,((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr h).symm,
    r,(card_shifts _ _).trans v,by omega⟩

#print axioms extend

end Common

end ThreeCubesResearch.NX
