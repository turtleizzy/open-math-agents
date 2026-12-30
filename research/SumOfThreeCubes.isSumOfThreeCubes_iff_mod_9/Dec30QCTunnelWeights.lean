import Dec30QCTunnelDefect

/-! Combining the two local defects gives a uniform eliminant at every mixed power. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

open Rotor

def Keys (n D : ℤ) (A : Vec) (F : ℕ → Vec) (p q : ℕ) (K : ℤ) : Prop :=
  ∀ {B U}, Smooth p q B → Anchor n D A U B F → ∀ a : ℤ,
    (B:ℤ) ∣ a*alpha A D U → (B:ℤ) ∣ a*K

theorem weight_ne (hp : p.Prime) (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0)
    (e : cube A=n*D^3) (u : A 0 ≠ 0) (r : Fin 3) (j : ℕ) :
    weight p A r j ≠ 0 := by
  have h := Rotor.factor_ne nc dn e u r
  have m : A 0^2*Block.coeff A r ≠ 0 := by
    intro k
    exact h (by rw [Rotor.factor,mul_assoc,k,mul_zero])
  exact mul_ne_zero m (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))

theorem keys (f : Row n F) (pr : Primes p q) (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0)
    (e : cube A=n*D^3) (u : A 0 ≠ 0) (np : ¬MeshSharp.AtPrime F p D A)
    (nq : ¬MeshSharp.AtPrime F q D A) :
    ∃ K : ℤ, 0 < K ∧ Keys n D A F p q K := by
  unfold MeshSharp.AtPrime at np nq
  push Not at np nq
  obtain ⟨i,r,hp⟩ := np
  obtain ⟨j,s,hq⟩ := nq
  let a := weight p A r i
  let b := weight q A s j
  have an : a ≠ 0 := weight_ne pr.left nc dn e u r i
  have bn : b ≠ 0 := weight_ne pr.right nc dn e u s j
  refine ⟨(a*b)^2,sq_pos_of_ne_zero (mul_ne_zero an bn),?_⟩
  intro B U m z t d
  have pb : 0 < B := by
    obtain ⟨k,l,eq⟩ := m
    rw [eq]
    exact Nat.mul_pos (pow_pos pr.left.pos _) (pow_pos pr.right.pos _)
  obtain ⟨k,l,rfl⟩ := m
  have cp := defect.lower hp f pr.left z pb (dvd_mul_right (p^k) (q^l)) e d
  have cq := defect.lower hq f pr.right z pb (dvd_mul_left (q^l) (p^k)) e d
  have co := ((Nat.coprime_primes pr.left pr.right).mpr pr.apart).pow k l
  have cop := co.isCoprime
  rw [Nat.cast_pow,Nat.cast_pow] at cop
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  apply cop.mul_dvd
  · rw [show t*(a*b)^2=t*a*(a*b^2) by ring]
    exact dvd_mul_of_dvd_left cp _
  · rw [show t*(a*b)^2=t*b*(a^2*b) by ring]
    exact dvd_mul_of_dvd_left cq _

#print axioms keys

end
end Tunnel

end ThreeCubesResearch.QC
