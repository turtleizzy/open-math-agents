import Dec30SCritLoad

/-! Dyadic integration of the clipped catalog size. -/
namespace ThreeCubesResearch.SCrit.Dyadic
open Stride FX.Mesh DyadicCount Finset
open scoped Classical

variable {b m i j N : ℕ} {S B : Bits} {n : ℤ} {T : ℕ → Vec} {P : Vec}

def cap (i : ℕ) : ℕ := 2^(i^4+14)
def costCeil (m : ℕ) : ℕ := 2^(100000*m^3)

theorem pointwise (row : Row n T)
    (a : Setup (axis T (LC.modAt b S)) (b:ℤ) S B N)
    {C : ℕ} {x : Bits} (s : x ⊆ S)
    (h : ¬ Large (axis T (LC.modAt b S)) (modulus b x) (threshold i)) :
    LC.loadAt n T C (LC.modAt b x) ≤ cap i := by
  have bp : 0 < b := by exact_mod_cast a.pos
  have q := LC.modAt.pos bp (show LC.primes S from a.primes)
  have u := a.unit
  rw [modAt_eq] at u h
  have k := catalog_count row q (LC.modAt.dvd b s) u (by unfold threshold; positivity) h
  apply (min_le_left _ C).trans
  rw [cap,pow_add,mul_comm]
  unfold threshold at k
  norm_num at k ⊢
  exact_mod_cast k

theorem cap_step (hm : 65536 ≤ m) (hi : 16 ≤ i) (h : i ≤ 16*m) :
    cap (i+1) ≤ 2^(target i) * costCeil m := by
  obtain ⟨u,v,w,z⟩ := LC.monomial hm
  have e : 12*i^3 ≤ i^4 := by
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have t := Nat.sub_add_cancel e
  have k := Nat.pow_le_pow_left h 3
  have l := Nat.pow_le_pow_left h 2
  unfold cap target costCeil
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  linarith

theorem tail_cost (a : Setup P (b:ℤ) S B N)
    (hm : 65536 ≤ m) (hi : 16 ≤ i) (h : i ≤ 16*m) (few : #B ≤ dim i) :
    #(tail P b S (threshold i)) * cap (i+1) ≤ costCeil m * #S.powerset := by
  apply (Nat.mul_le_mul_left _ (cap_step hm hi h)).trans
  rw [← mul_assoc,mul_comm (costCeil m),card_powerset]
  exact Nat.mul_le_mul_right _ (a.count hi few)

theorem increment (f : Bits → ℕ)
    (h : ∀ x ⊆ S, ¬ Large P (modulus b x) (threshold i) → f x ≤ cap i) :
    (∑ x ∈ S.powerset, min (f x) (cap (i+1))) ≤
    (∑ x ∈ S.powerset, min (f x) (cap i)) + #(tail P b S (threshold i)) * cap (i+1) := by
  rw [← Nat.nsmul_eq_mul,← sum_const,tail,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  split_ifs with e
  · exact (min_le_right _ _).trans (Nat.le_add_left _ _)
  rw [add_zero,min_eq_left (h x (mem_powerset.mp hx) e)]
  exact min_le_left _ _

theorem integrate (f : Bits → ℕ) (a : Setup P (b:ℤ) S B N)
    (hm : 65536 ≤ m) (hj : 16 ≤ j) (few : #B ≤ 2^(j^2)) (room : j^4 ≤ m^3)
    (bound : ∀ i, ∀ x ⊆ S, ¬ Large P (modulus b x) (threshold i) → f x ≤ cap i)
    (ji : j ≤ i) (large : i ≤ 16*m) :
    (∑ x ∈ S.powerset, min (f x) (cap i)) ≤ (i+1)*(costCeil m * #S.powerset) := by
  induction i, ji using Nat.le_induction with
  | base =>
    have u : cap j ≤ costCeil m := by
      obtain ⟨_,_,_,_⟩ := LC.monomial hm
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply le_trans (b := ∑ _x ∈ S.powerset, costCeil m)
    · exact sum_le_sum fun x _ => (min_le_right _ _).trans u
    rw [sum_const,Nat.nsmul_eq_mul,mul_comm #S.powerset]
    exact Nat.le_mul_of_pos_left _ (by omega)
  | succ i ji ih =>
    have fb : #B ≤ dim i :=
      few.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left ji 2))
    apply (increment (i:=i) f (bound i)).trans
    rw [add_mul (i+1) 1,one_mul]
    exact Nat.add_le_add (ih (by omega)) (tail_cost a hm (hj.trans ji) (by omega) fb)

theorem pay_all (hm : 65536 ≤ m) :
    (16*m+1)*costCeil m ≤ 2^(LC.budget m) := by
  obtain ⟨_,_,_,_⟩ := LC.monomial hm
  apply (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans
  unfold costCeil LC.budget
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The clipped catalog size has subexponential mean, with an explicit
exponent cubic in the fourth root of the clipping exponent. -/
theorem load_sum (row : Row n T)
    (setup : Setup (axis T (LC.modAt b S)) (b:ℤ) S B N)
    (hm : 65536 ≤ m) (hj : 16 ≤ j) (few : #B ≤ 2^(j^2)) (room : j^4 ≤ m^3) :
    (∑ x ∈ S.powerset, LC.loadAt n T (2^(LC.height m)) (LC.modAt b x)) ≤
    2^(LC.budget m) * S.powerset.card := by
  let f (x : Bits) := LC.loadAt n T (2^(LC.height m)) (LC.modAt b x)
  have j0 : j ≤ m := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Nat.zero_le m)
    exact room.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have c : ∀ x, f x ≤ cap (16*m) := by
    intro x
    apply (min_le_right _ _).trans
    unfold cap
    rw [LC.height_eq]
    exact Nat.pow_le_pow_right (by decide) (by linarith)
  have r := integrate f setup hm hj few room (fun _ _ s => pointwise row setup s)
    (show j ≤ 16*m by omega) le_rfl
  simp only [min_eq_left (c _)] at r
  rw [← mul_assoc] at r
  exact r.trans (Nat.mul_le_mul_right _ (pay_all hm))

#print axioms pointwise
#print axioms tail_cost
#print axioms increment
#print axioms integrate
#print axioms load_sum

end ThreeCubesResearch.SCrit.Dyadic
