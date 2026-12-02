import PrimeCofactorTargets

/-! A single prime value supplies one common third coordinate for
all the different representations of the binary summand. Distinct sums
of the three coordinates certify inequivalence under every permutation. -/

namespace ThreeCubesResearch.MultiplePrimeCofactors

open PrimeDenominatorForms PrimeDenominatorClasses BinaryTangent PrimeCofactorTargets

theorem transfer (pv : TranslatedPrimeValues) {N M : ℕ} (hn : 2≤N) (hm : M≠0)
    {g a b c : ℤ} (ha : 0<a) (hb : 0<b) (hg : g≠0)
    (cgN : IsCoprime (N:ℤ) g) (cgM : IsCoprime (M:ℤ) g)
    (seed : a^3+b^3+c^3=(N:ℤ)*g)
    {I : Type*} (A B : I → ℤ) (pairs : ∀ i, (A i)^3+(B i)^3=a^3+b^3)
    (distinct : Function.Injective (fun i => A i+B i)) (L : ℕ) :
    ∃ (p : ℕ) (X Y : I → ℤ) (Z : ℤ), p.Prime ∧ max N L<p ∧ (p:ZMod M)=g ∧
      (∀ i, (X i)^3+(Y i)^3+Z^3=(N:ℤ)*p) ∧
      Function.Injective (fun i => X i+Y i+Z) := by
  have n0 : (N:ℤ)≠0 := by omega
  have irr := cofactor_irred n0 ha hb hg seed
  have fg : form g (3*c^2) (3*c*N) ((N:ℤ)^2) 1 0=g := by simp [form]
  obtain ⟨p,u,v,hp,hl,he,ef⟩ := prime_at_residue pv hg (cgN.pow_left.symm) irr M hm 1 0
    (by rw [fg]; exact cgM) (max N L)
  have hu : u≠0 := by
    intro zero
    subst u
    have hd : (N:ℤ)∣p := ⟨N*v^3,by
      simp only [form,zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),
        mul_zero,zero_mul,zero_add,add_zero] at ef
      linear_combination -ef⟩
    have nd : N∣p := by exact_mod_cast hd
    rcases (Nat.dvd_prime hp).1 nd with h|h <;> omega
  refine ⟨p,(fun i => A i*u),(fun i => B i*u),c*u+N*v,hp,hl,by simpa [fg] using he,?_,?_⟩
  · intro i
    have s : (A i)^3+(B i)^3+c^3=(N:ℤ)*g := by rw [pairs,seed]
    simpa [ef] using cofactor_identity s u v
  · intro i j eq
    apply distinct
    have h : (A i+B i)*u=(A j+B j)*u := by
      dsimp only at eq
      linear_combination eq
    exact mul_right_cancel₀ hu h

/-- Two pairs on one nonzero cubic fiber with the same sum coincide up to a swap. -/
theorem sum_identifies_pair {x y u v : ℚ} (d : x^3+y^3≠0)
    (h : x^3+y^3=u^3+v^3) (s : x+y=u+v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have sn : x+y≠0 := by
    intro e
    apply d
    calc x^3+y^3=(x+y)*(x^2-x*y+y^2) := by ring
         _ = 0 := by rw [e,zero_mul]
  have prodzero : (x+y)*((x-u)*(x-v))=0 := by
    have ev : v=x+y-u := by linarith
    rw [ev] at h ⊢
    linear_combination h/3
  rcases mul_eq_zero.mp ((mul_eq_zero.mp prodzero).resolve_left sn) with a|b
  · left; constructor <;> linarith
  · right; constructor <;> linarith

end ThreeCubesResearch.MultiplePrimeCofactors
