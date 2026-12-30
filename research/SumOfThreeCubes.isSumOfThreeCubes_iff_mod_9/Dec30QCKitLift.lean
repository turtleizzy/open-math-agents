import Dec30QCKitPoint

/-! An elementary compatible sequence of roots, including when the prime equals three. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

def ram (p : ℕ) : ℤ := if p=3 then 3 else 1
def der (p : ℕ) : ℤ := if p=3 then 1 else 3

def Ready (p : ℕ) (c : ℤ) (k : ℕ) (t : ℤ) :=
  (t:ZMod p) ≠ 0 ∧ ram p*(p:ℤ)^(k+1) ∣ t^3-c

def Local (c : ℤ) (p : ℕ) := ∃ t, Ready p c 0 t

variable {p k : ℕ} {c t : ℤ}

theorem der_ne (hp : p.Prime) : (der p:ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  unfold der
  split
  · simp
  next e =>
    intro h
    have z : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    exact e ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp z)

theorem step_ready (hp : p.Prime) (h : Ready p c k t) :
    ∃ u, Ready p c (k+1) u ∧ t ≡ u [ZMOD (p:ℤ)^(k+1)] := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨ht,v,hv⟩ := h
  let m := (p:ℤ)^(k+1)
  let z := (der p:ZMod p) * (t:ZMod p)^2
  let s := ((-(v:ZMod p))/z).val
  have nz : z ≠ 0 := mul_ne_zero (der_ne hp) (pow_ne_zero _ ht)
  have d : (p:ℤ) ∣ v + der p*t^2*s := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show (s:ZMod p) = _ by exact ZMod.natCast_zmod_val _]
    change _ + z * (_ / z) = _
    rw [mul_div_cancel₀ _ nz,add_neg_cancel]
  have f : (p:ℤ) ∣ m := dvd_pow_self _ (by omega)
  have g : ram p ∣ m := dvd_trans (by unfold ram;split <;> simp [*]) f
  have a : ram p * der p = 3 := by unfold ram der;split <;> decide
  refine ⟨t+m*s,⟨?_,?_⟩,?_⟩
  · simpa [(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr f] using ht
  · change t^3-c=ram p*m*v at hv
    rw [pow_succ]
    change ram p*(m*p) ∣ _
    rw [show (t+m*s)^3 - c =
      ram p*m*(v+der p*t^2*s) + (m*m)*(3*t*s^2+m*s^3) by
      linear_combination hv - m*t^2*s*a]
    apply dvd_add
    · rw [←mul_assoc]
      exact mul_dvd_mul (dvd_refl _) d
    · have a3 : ram p ∣ 3 := ⟨der p,a.symm⟩
      have b : ram p ∣ 3*t*s^2+m*s^3 :=
        dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a3 _) _) (dvd_mul_of_dvd_left g _)
      rw [mul_comm (m*m)]
      exact mul_dvd_mul b (mul_dvd_mul (dvd_refl _) f)
  rw [Int.modEq_iff_dvd,add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem sequence_ready (hp : p.Prime) (h : Local c p) :
    ∃ a : ℕ → ℤ, (∀ j, (p:ℤ)^j ∣ a j^3-c) ∧
      ∀ i j, i ≤ j → a i ≡ a j [ZMOD (p:ℤ)^i] := by
  let T (j : ℕ) := {u : ℤ // Ready p c j u}
  obtain ⟨t,ht⟩ := h
  have step (j : ℕ) (u : T j) :
      ∃ v : T (j+1), u.val ≡ v.val [ZMOD (p:ℤ)^(j+1)] := by
    obtain ⟨v,hv,e⟩ := step_ready hp u.property
    exact ⟨⟨v,hv⟩,e⟩
  let seq : ∀ j, T j := Nat.rec ⟨t,ht⟩ (fun j u => (step j u).choose)
  refine ⟨fun j => (seq j).val,fun j => ?_,fun i j hij => ?_⟩
  · exact dvd_trans (dvd_trans (pow_dvd_pow _ (by omega : j ≤ j+1)) (dvd_mul_left _ _))
      (seq j).property.2
  induction j, hij using Nat.le_induction with
  | base => exact Int.ModEq.refl _
  | succ j h ih =>
    exact ih.trans (((step j (seq j)).choose_spec).of_dvd (pow_dvd_pow _ (by omega)))

#print axioms sequence_ready

end Kit

end ThreeCubesResearch.QC
