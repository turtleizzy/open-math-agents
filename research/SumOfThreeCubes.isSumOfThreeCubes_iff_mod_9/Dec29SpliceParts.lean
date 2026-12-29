import Dec29SpliceCut
import Dec29StrideGrowth

/-! The good part and the supported part of every modulus can be chosen in divisibility chains. -/
namespace ThreeCubesResearch.Splice

open Stride

structure Parts (D L : ℕ) where
  G : ℕ → ℕ
  B : ℕ → ℕ
  gd : ∀ j, G j∣G (j+1)
  bd : ∀ j, B j∣B (j+1)
  eq : ∀ j, G j * B j = modulus j
  cop : ∀ j, D.Coprime (G j)
  sup : ∀ j, ∃ k : ℕ, B j ∣ D^k
  bound : ∀ j, B j ≤ 2^(cost L j)

theorem parts {D L : ℕ} (a : D.Coprime L.factorial) (d : D.Coprime 2) :
    Nonempty (Parts D L) := by
  choose g b h using fun j => split_jump j a d
  let G : ℕ → ℕ := Nat.rec 1 (fun j u => u * g j)
  let B : ℕ → ℕ := Nat.rec 1 (fun j u => u * b j)
  have gs (j : ℕ) : G (j+1)=G j * g j := rfl
  have bs (j : ℕ) : B (j+1)=B j * b j := rfl
  refine ⟨G,B,fun j => by rw [gs];exact dvd_mul_right _ _,
    fun j => by rw [bs];exact dvd_mul_right _ _,?_,?_,?_,?_⟩
  · intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [gs,bs,mul_mul_mul_comm,ih,(h j).1];rfl
  · intro j
    induction j with
    | zero => exact Nat.coprime_one_right _
    | succ j ih => rw [gs];exact ih.mul_right (h j).2.1
  · intro j
    induction j with
    | zero => exact ⟨0,one_dvd _⟩
    | succ j ih =>
      obtain ⟨k,e⟩ := ih
      obtain ⟨l,f⟩ := (h j).2.2.1
      exact ⟨k+l,by rw [bs,pow_add];exact mul_dvd_mul e f⟩
  intro j
  induction j with
  | zero => exact one_le_pow₀ (by decide)
  | succ j ih => rw [bs];exact (Nat.mul_le_mul_right _ ih).trans (h j).2.2.2

theorem cost_le (L c j : ℕ) (u : 0< c) (w : L=4*c+4) : cost L j ≤ j/(2*c) := by
  have k : (L+1)*(2*c) ≤ 2^L :=
    le_trans (by rw [w];nlinarith : (L+1)*(2*c) ≤ L^2) (sq_le (by omega))
  apply (Nat.le_div_iff_mul_le (by omega : 0<2*c)).mpr
  calc
    cost L j * (2*c) ≤ ((L+1)*(j/2^L))*(2*c) := Nat.mul_le_mul_right _ (by
      unfold cost
      rw [add_mul,one_mul]
      exact Nat.add_le_add_left (padicValNat_factorial_le _ _) _)
    _ = j/2^L*((L+1)*(2*c)) := by ring
    _ ≤ j/2^L*2^L := Nat.mul_le_mul_left _ k
    _ ≤ j := Nat.div_mul_le_self _ _

#print axioms parts
#print axioms cost_le

end ThreeCubesResearch.Splice
