import Dec31ACDirection

/-! Removing all scalar factors costs at most three quarters of the total logarithmic size. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

open Finset
open scoped Classical

variable {I : Finset ℕ} {L : ℕ}
  {T F : ℕ → Vec} {a₀ : ℕ → ℤ}

theorem remove_factor {u v : ℕ} (h : 0 < u) (l : 0 < v) (b : v^4 ≤ u^3) :
    ∃ s, s ∣ u ∧ u ≤ s^4 ∧ ∀ x : ℕ, u ∣ v*x → s ∣ x := by
  let d := u.gcd v
  have e : d ∣ u := Nat.gcd_dvd_left _ _
  have f : d ∣ v := Nat.gcd_dvd_right _ _
  have p : 0 < d := Nat.gcd_pos_of_pos_left _ h
  refine ⟨u/d,Nat.div_dvd_of_dvd e,?_,fun x g => ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (pow_pos p 4)
    rw [← mul_pow,Nat.mul_div_cancel' e]
    have r := (Nat.pow_le_pow_left (Nat.le_of_dvd l f) 4).trans b
    exact (Nat.mul_le_mul_right u r).trans (le_of_eq (pow_succ u 3).symm)
  apply (Nat.coprime_div_gcd_div_gcd p).dvd_of_dvd_mul_left
  apply (mul_dvd_mul_iff_left (Nat.ne_of_gt p)).mp
  rw [←mul_assoc,Nat.mul_div_cancel' e,Nat.mul_div_cancel' f]
  exact g

def baseProduct (I : Finset ℕ) := ∏ q ∈ I, q

theorem prime_cover (f : Squarefree (baseProduct I)) (x : ℕ)
    (h : ∀ q ∈ I, q ∣ x) : baseProduct I ∣ x := by
  apply Int.natCast_dvd_natCast.mp
  apply squarefree_dvd f
  intro p hp d
  obtain ⟨q,t,c⟩ := (hp.prime.dvd_finsetProd_iff (fun i => i)).mp d
  exact Int.natCast_dvd_natCast.mpr (c.trans (h q t))

theorem aggregate (f : Squarefree (baseProduct I)) {w : ℕ → ℕ}
    (l : ∀ q ∈ I, 0 < w q) (u : ∀ q ∈ I, (w q)^4 ≤ q^3) :
    ∃ s, s ∣ baseProduct I ∧ baseProduct I ≤ s^4 ∧
      ∀ x : ℤ, (∀ q ∈ I, q ∣ w q*x.natAbs) → (s:ℤ) ∣ x := by
  have t : (∏ q ∈ I, w q)^4 ≤ (baseProduct I)^3 := by
    unfold baseProduct
    rw [←Finset.prod_pow,←Finset.prod_pow]
    exact Finset.prod_le_prod' u
  obtain ⟨s,g,a,r⟩ := remove_factor (Nat.pos_of_ne_zero f.ne_zero) (Finset.prod_pos l) t
  refine ⟨s,g,a,fun x e => Int.natCast_dvd.mpr (r _ ?_)⟩
  apply prime_cover f
  intro q c
  exact (e q c).trans (mul_dvd_mul (Finset.dvd_prod_of_mem w c) (dvd_refl _))

#print axioms aggregate

end
end ThreeCubesResearch.AC
