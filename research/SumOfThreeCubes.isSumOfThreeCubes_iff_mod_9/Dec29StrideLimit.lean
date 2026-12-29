import Dec29StridePersist

/-! Limits at every prime and exact tangency on a common tail. -/
namespace ThreeCubesResearch.Stride

variable {s : Path} {n : ℤ} {p e J L : ℕ}

theorem Rate.terms (u : Rate s n p e J) (a : Fin 3) (r : ℕ) :
    (p:ℤ)^r ∣ s.T (J+(r+1)*e) a - s.T (J+r*e) a := by
  refine u.delta (by omega) ?_ ?_ a
  · rw [Nat.add_mul];omega
  · rw [Nat.le_div_iff_mul_le u.pos]; omega

variable [hp : Fact p.Prime] (u : Rate s n p e J)

noncomputable def Rate.limit (u : Rate s n p e J) (a : Fin 3) : ℤ_[p] :=
  PadicInt.ofIntSeq (fun r => s.T (J+r*e) a)
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p (u.terms a))

theorem Rate.read (a : Fin 3) {r j : ℕ} (hr : J+r*e ≤ j) :
    PadicInt.toZModPow r (u.limit a) = s.T j a := by
  have dv := u.delta (by omega : J ≤ J+r*e) hr
    (by rw [Nat.le_div_iff_mul_le u.pos]; omega : r≤(J+r*e)/e) a
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^r)).mpr (by simpa using dv)
  rw [Int.cast_sub,sub_eq_zero] at eq
  unfold Rate.limit
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ (u.terms a)]
  exact eq.symm

theorem Rate.value :
    (u.limit 0)^3+(u.limit 1)^3+(u.limit 2)^3=n := by
  apply PadicInt.ext_of_toZModPow.mp
  intro r
  let j := J+r*e
  have v : (p:ℤ)^r ∣ cube (s.T j)-n :=
    (pow_dvd_pow _ (show r≤ j/e by rw [Nat.le_div_iff_mul_le u.pos];unfold j;omega)).trans
      ((dvd_mul_left _ (s.q j)).trans (u.surplus j (by unfold j;omega)))
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^r)).mpr (by simpa using v)
  simp only [map_add,map_pow,map_intCast,u.read _ (show J+r*e≤ j from le_rfl)]
  unfold cube at eq
  push_cast at eq
  exact sub_eq_zero.mp eq

theorem Rate.tangent (ps : Persistent s n L) (i : ℕ) (hi : L ≤ i) :
    s.step i 0*(u.limit 0)^2+s.step i 1*(u.limit 1)^2+s.step i 2*(u.limit 2)^2=0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro r
  obtain ⟨K,hK⟩ := ps i hi hp.out u r
  let j := J+r*e+K
  have dv := hK j (by unfold j;omega)
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^r)).mpr (by simpa using dv)
  simp only [map_add,map_mul,map_pow,map_intCast,map_zero,u.read _ (show J+r*e≤ j by unfold j;omega)]
  unfold polar at eq
  push_cast at eq
  exact eq

#print axioms Rate.read
#print axioms Rate.value
#print axioms Rate.tangent

end ThreeCubesResearch.Stride
