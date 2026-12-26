import Dec26JacobiInverse

/-! The trace of a primary Jacobi sum is a cube modulo its own prime.
At every rational prime dividing the trace the other Jacobi symbol is
trivial. Applying the inverse character formula gives the result. -/

namespace ThreeCubesResearch.AdjustedCubic
open EisensteinResidual QuadraticAlgebra CubicJacobi PrimeImage CubicFrobenius
open CubicLocal

def tr (C : Eis) : ℤ := 2*C.re-C.im

theorem tr_eq (C : Eis) : (tr C:Eis)=C+star C := by ext <;> simp [tr]; ring

theorem tr_image {p : ℕ} [Fact p.Prime] (C : Eis) (f : Eis →+* ZMod p)
    (hn : (p:ℤ)∣C.norm) (hf : f C ≠ 0) : (tr C:ZMod p) = f C := by
  have hs : f (star C) = 0 := by
    apply (mul_eq_zero.mp (show f C*f (star C)=0 from ?_)).resolve_left hf
    rw [←map_mul,←algebraMap_norm_eq_mul_star]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd C.norm p).mpr hn
  rw [←map_intCast f,tr_eq,map_add,hs,add_zero]

lemma tr_not_three {C : Eis} (hn : ¬3∣C.norm) : ¬3 ∣ tr C := by
  intro h
  have hd : (3:ℤ)∣(tr C)^2 + 3*C.im^2 :=
    dvd_add (dvd_pow h (by decide)) (dvd_mul_right _ _)
  rw [show (tr C)^2+3*C.im^2 = 4*C.norm by rw [norm_formula];unfold tr;ring] at hd
  exact hn ((Int.prime_three.dvd_or_dvd hd).resolve_left (by decide))

variable {p : ℕ} [hp : Fact p.Prime] {χ : MulChar (ZMod p) Eis}

theorem trace_trivial (sp : p%3=1) (ho : orderOf χ=3)
    (nt : ¬(p:ℤ)∣tr (jacobiSum χ χ)) : χ (tr (jacobiSum χ χ):ZMod p)=1 := by
  let J := jacobiSum χ χ
  let T := tr J
  have hn : J.norm=(p:ℤ) := norm_sum ho
  have n3 : ¬3∣J.norm := by
    rw [hn]
    exact_mod_cast (show ¬3∣p by omega)
  have tn : T.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (fun h =>
    nt (show (p:ℤ)∣T by rw [h];exact dvd_zero _))
  have ft : χ (T.natAbs:ZMod p)=1 := by
    rw [←Nat.prod_primeFactorsList tn,Nat.cast_list_prod,map_list_prod]
    apply List.prod_eq_one
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    have pr := Nat.prime_of_mem_primeFactorsList hq
    have dv := List.dvd_prod hq
    rw [Nat.prod_primeFactorsList tn] at dv
    have dq : (q:ℤ)∣tr J := Int.natCast_dvd.mpr dv
    have nq : q≠3 := fun e => tr_not_three n3 (by subst q; exact dq)
    have np : p≠q := fun e => nt (by subst q;exact dq)
    have nf : ¬(q:ℤ)∣J.norm := by
      rw [hn,Int.ofNat_dvd,Nat.prime_dvd_prime_iff_eq pr hp.out]
      exact Ne.symm np
    have di : (q:ℤ)∣(J*J).im := by
      rw [show (J*J).im=tr J * J.im by rw [im_mul]; unfold tr;ring]
      exact dvd_mul_of_dvd_left dq _
    exact trivial pr nf (fun e => (nq e).elim) (fun _ => di) (jacobi sp pr np ho)
  change χ (T:ZMod p)=1
  rcases Int.natAbs_eq T with h|h
  · rw [h,Int.cast_natCast]
    exact ft
  · rw [h,Int.cast_neg,Int.cast_natCast,←neg_one_mul (T.natAbs:ZMod p),map_mul,ft,mul_one]
    exact (kernel_iff ho (by simp : (-1:ZMod p) ≠ 0)).mpr ⟨-1,by ring⟩

theorem jacobi_at_self (sp : p%3=1) (ho : orderOf χ=3)
    (f : Eis →+* ZMod p) (nf : f (jacobiSum χ χ)≠0) :
    (f (jacobiSum χ χ))^((p-1)/3)=1 := by
  have e := tr_image _ f (dvd_of_eq (norm_sum ho).symm) nf
  have ht : (tr (jacobiSum χ χ):ZMod p)≠0 := by rw [e]; exact nf
  have nt := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ht
  have hi := jacobi_inverse sp ho f nf ht
  rwa [trace_trivial sp ho nt,map_one,one_mul,e] at hi

#print axioms jacobi_at_self

end ThreeCubesResearch.AdjustedCubic
