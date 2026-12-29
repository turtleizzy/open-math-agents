import Dec29TensorFieldCubes

/-! The pencil degree contradicts the leading valuation at any ramified target prime. -/
namespace ThreeCubesResearch.TensorField

open Polynomial MapThree AGI
noncomputable section

local instance : CharZero L := charZero_of_injective_ringHom ι.injective


def level (a : ℚ) : L := ((9*a:ℚ):L)/ι u

theorem iu_ne : ι u ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr u_ne

variable {a b : ℚ} {d : ℕ}

theorem scaled_link {r : L} {j : ℕ} (ha : a≠0) (hb : b≠0) (hj : j=1 ∨ j=2) :
    (b:L)≠level a^j*r^3 := by
  intro h
  have ht : 9*a≠0 := mul_ne_zero (by norm_num) ha
  have he : (((9*a:ℚ):L))≠0 := by exact_mod_cast ht
  apply weighted_exclusion (div_ne_zero hb (pow_ne_zero j ht)) hj r
  rw [Rat.cast_div,Rat.cast_pow]
  unfold level at h
  rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ iu_ne)] at h
  rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ he)]
  linear_combination -h

theorem level_noncube (ha : a≠0) (x : L) : x^3 ≠ level a := by
  intro hx
  apply weighted_exclusion (q:=(9*a:ℚ)^2) (pow_ne_zero 2 (mul_ne_zero (by norm_num) ha)) (Or.inl rfl : 1=1 ∨ 1=2) (x^2*ι u)
  rw [mul_pow,← pow_mul,show 2*3=3*2 by decide,pow_mul,hx,pow_one,Rat.cast_pow]
  unfold level
  have := iu_ne
  field_simp

theorem no_link (ha : a≠0) (hb : ¬Linked 3 b) :
    ¬Linked (level a) (b:L) := by
  have hb0 : b≠0 := fun e => hb ⟨0,Or.inl (by simp [e])⟩
  rintro ⟨x,h|h|h⟩
  · exact rational_exclusion hb x h.symm
  · exact scaled_link (r:=x) ha hb0 (Or.inl rfl) (by simpa using h)
  exact scaled_link (r:=x) ha hb0 (Or.inr rfl) h

def Pencils {M : Type*} [Field M] (s t : M) (d : ℕ) : Prop :=
  ∀ [Fact (Irreducible (X^3-C s))], Pencil (AdjoinRoot.of (X^3-C s) t) d

theorem powers {M : Type*} [Field M] [CharZero M] {s t : M} (h : Pencils s t d)
    (hs : ∀ x : M, x^3≠s) (ht : ¬ Linked s t) : 3 ∣ d+1 := by
  let _ : Fact (Irreducible (X^3-C s)) :=
    ⟨X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3) hs⟩
  by_contra hd
  unfold Pencils at h
  exact ht (Pencil.linked h hd)

theorem forced_three (ha : a≠0) (hb : ¬Linked 3 b)
    (rows : Pencils (level a) (b:L) d) : 3 ∣ d+1 := by
  exact powers rows (level_noncube ha) (no_link ha hb)

theorem incompatible {p : ℕ} [Fact p.Prime] {c : ℚ}
    (ha : a≠0) (hb : ¬Linked 3 b)
    (hc : c≠0) (hv : ¬3 ∣ padicValRat p b)
    (head : padicValRat p (c^3*a^(d+1)/b)=0)
    (rows : Pencils (level a) (b:L) d) : False := by
  have hb0 : b≠0 := fun e => hb ⟨0,Or.inl (by simp [e])⟩
  have h := leading_unit ha hb0 hc head
  rw [padicValRat.div hb0 (pow_ne_zero _ ha),padicValRat.pow] at h
  exact (ramified hv h).2 (forced_three ha hb rows)

#print axioms scaled_link
#print axioms level_noncube
#print axioms no_link
#print axioms forced_three
#print axioms incompatible
end

end ThreeCubesResearch.TensorField
