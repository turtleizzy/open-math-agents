import RoughSixthPowerTransfer
import PowerResidueSixthSupply

/-! A fixed integral scaling allows cancellation to be restricted to power residues
of any prescribed order divisible by three. -/
namespace ThreeCubesResearch.PowerResidueSixthTransfer
open SumOfThreeCubes RoughSixthPowerTransfer PowerResidueSixthSupply

def Scale (N : ℕ) : ℤ := 6*(conductor (3*N))^N

def FixedAt (N : ℕ) : Prop := ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) →
    IsSumOfThreeCubes ((Scale N)^3*n) → IsSumOfThreeCubes n

def ResidueAt (N : ℕ) : Prop := ∃ B : ℕ, ∀ (p e : ℕ) (h : ℤ),
    p.Prime → B<p → (conductor (3*N))∣h → ¬(p:ℤ)∣72*h →
    (∃ x : ℤ, (p:ℤ)∣h-x^(3*N)) →
    IsSumOfThreeCubes ((p:ℤ)^(6*N*e)*(72*h)) → IsSumOfThreeCubes (72*h)

theorem raise_twist {m : ℤ} {N : ℕ} (hN : 0<N) (d : ℕ)
    (hy : IsSumOfThreeCubes ((d:ℤ)^6*m)) : IsSumOfThreeCubes ((d:ℤ)^(6*N)*m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨x,y,z,e⟩ := hy
  refine ⟨(d:ℤ)^(2*k)*x,(d:ℤ)^(2*k)*y,(d:ℤ)^(2*k)*z,?_⟩
  rw [show 6*(k+1)=(2*k)*3+6 by omega,pow_add,pow_mul,mul_assoc,e]
  ring

theorem twist_residue {p N : ℕ} {h : ℤ} (q : ℕ) (hr : ∃ x : ℤ, (p:ℤ)∣h-x^(3*N)) :
    ∃ y : ℤ, (p:ℤ)∣(q:ℤ)^(6*N)*h-y^(3*N) := by
  obtain ⟨x,v,eq⟩ := hr
  refine ⟨(q:ℤ)^2*x,(q:ℤ)^(6*N)*v,?_⟩
  rw [mul_pow,← pow_mul,show 2*(3*N)=6*N by omega]
  linear_combination (q:ℤ)^(6*N)*eq

theorem fixed_multiple {N : ℕ} (hN : 0<N) (ht : ResidueAt N) (h : ℤ)
    (hC : conductor (3*N) ∣ h) : IsSumOfThreeCubes (72*h) := by
  by_cases hz : h=0
  · exact ⟨0,0,0,by simp [hz]⟩
  obtain ⟨B,cancel⟩ := ht
  have nz : 72*h≠0 := mul_ne_zero (by norm_num) hz
  obtain ⟨d,hd,hc,hy,roots⟩ := PowerResidueSixthSupply.exists_avoiding N hN h hC
    (B.factorial*(72*h).natAbs) (Nat.mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.mpr nz))
  apply clear_power_twists (6*N) (72*h) d hd _ (raise_twist hN d hy)
  intro p e q hp hpd _ hpq
  obtain ⟨hb,hn⟩ := prime_above_cutoff hc hp hpd
  have eq : (q:ℤ)^(6*N)*(72*h)=72*((q:ℤ)^(6*N)*h) := by ring
  have good := coprime_power (6*N) hp hpq hn
  rw [eq] at good ⊢
  exact cancel p e _ hp hb (dvd_mul_of_dvd_right hC _) good (twist_residue q (roots p hp hpd))

theorem equivalence (N : ℕ) (hN : 0<N) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
      FixedAt N ∧ ResidueAt N := by
  constructor
  · intro h
    refine ⟨fun n hn _ => (h n).2 hn,⟨3,?_⟩⟩
    intro p e u hp hb hc hgood hroot hy
    apply (h _).2
    change ¬ ((72*u:ℤ)%9=4%9 ∨ (72*u:ℤ)%9=5%9)
    omega
  · rintro ⟨fixed,res⟩ n
    refine ⟨mod_9_of_isSumOfThreeCubes n,fun hn => fixed n hn ?_⟩
    let c := conductor (3*N)
    have dc : c∣3*c^(3*N)*n := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self c (by omega : 3*N≠0)) 3) n
    have eq : (Scale N)^3*n=72*(3*c^(3*N)*n) := by
      dsimp [Scale,c]
      rw [mul_pow,← pow_mul,Nat.mul_comm N 3]
      ring
    rw [eq]
    exact fixed_multiple hN res _ dc

#print axioms equivalence
end ThreeCubesResearch.PowerResidueSixthTransfer
