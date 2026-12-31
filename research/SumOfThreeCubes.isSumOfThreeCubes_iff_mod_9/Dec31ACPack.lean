import Dec31ACProduct

/-! Greedy packing of small prime factors into squarefree products on one height scale. -/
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

variable {M Y₀ c₀ d₀ k₀ t₀ : ℕ}

theorem divisor_band (t : 1 ≤ M) (l : M < s) (u : ∀ p : ℕ, p.Prime → p ∣ s → p ≤ M) :
    ∃ q, q ∣ s ∧ M < q ∧ q ≤ M^2 := by
  have ex : ∃ q : ℕ, q ∣ s ∧ M < q := ⟨s,dvd_refl _,l⟩
  obtain ⟨d,z⟩ := Nat.find_spec ex
  have ne : Nat.find ex ≠ 1 := ne_of_gt (t.trans_lt z)
  obtain ⟨p,hp,v⟩ := Nat.exists_prime_and_dvd ne
  have a := u p hp (v.trans d)
  have b : Nat.find ex / p ≤ M := by
    by_contra! f
    have q := Nat.find_min' ex ⟨(Nat.div_dvd_of_dvd v).trans d,f⟩
    exact q.not_gt (Nat.div_lt_self (by omega) hp.one_lt)
  exact ⟨_,d,z,by simpa only [Nat.mul_div_cancel' v,←sq] using Nat.mul_le_mul a b⟩

theorem pack (k : ℕ) (t : 1 ≤ M) (h : Squarefree s)
    (l : (M^2)^k < s) (u : ∀ p : ℕ, p.Prime → p ∣ s → p ≤ M) :
    ∃ I : Finset ℕ, I.card = k ∧ baseProduct I ∣ s ∧ ∀ q ∈ I, M < q ∧ q ≤ M^2 := by
  induction k generalizing s with
  | zero => exact ⟨∅,by simp [baseProduct]⟩
  | succ k ih =>
    have f : M < s := ((le_self_pow₀ t (by decide : (2:ℕ)≠0)).trans
      (le_self_pow₀ (one_le_pow₀ t) k.succ_ne_zero)).trans_lt l
    obtain ⟨q,d,a,b⟩ := divisor_band t f u
    obtain ⟨r,e⟩ := d
    have c : r ∣ s := ⟨q,by rw [e,mul_comm]⟩
    have v : (M^2)^k < r := by
      rw [pow_succ',e] at l
      exact lt_of_mul_lt_mul_left' ((Nat.mul_le_mul_right _ b).trans_lt l)
    obtain ⟨I,g,w,z⟩ := ih (h.squarefree_of_dvd c) v (fun p hp pd => u _ hp (pd.trans c))
    have j : q ∉ I := by
      intro bad
      have dv := (Finset.dvd_prod_of_mem (fun i => i) bad).trans w
      have r₀ : q*q ∣ s := by rw [e];exact mul_dvd_mul (dvd_refl _) dv
      exact (t.trans_lt a).ne' (Nat.isUnit_iff.mp (h q r₀))
    refine ⟨insert q I,by rw [Finset.card_insert_of_notMem j,g],?_,?_⟩
    · rw [baseProduct,Finset.prod_insert j,e]
      exact mul_dvd_mul (dvd_refl _) w
    intro p r
    rcases Finset.mem_insert.mp r with h|h
    · subst p; exact ⟨a,b⟩
    exact z p h

#print axioms pack

end
end ThreeCubesResearch.AC
