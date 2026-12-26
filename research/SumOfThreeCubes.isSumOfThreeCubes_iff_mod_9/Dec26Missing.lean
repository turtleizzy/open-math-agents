import Dec26PatchCRT

/-! At every admissible noncube there is a fixed two-coordinate
residue class which passes the equation modulo every modulus, yet
contains no solution even with a denominator prime to the class modulus. -/
namespace ThreeCubesResearch.CubicPatch

variable {n : ℤ} {M p : ℕ}

def Missing (n : ℤ) (M : ℕ) : Prop :=
  ∃ x y : ℤ,
    (∀ m : ℕ, m≠0 → ∃ a b z : ℤ,
      a≡x [ZMOD (M:ℤ)] ∧ b≡y [ZMOD (M:ℤ)] ∧
      a^3+b^3+z^3 ≡ n [ZMOD (m:ℤ)]) ∧
    (∀ a b z t : ℤ, IsCoprime t (M:ℤ) →
      a≡t*x [ZMOD (M:ℤ)] → b≡t*y [ZMOD (M:ℤ)] → a^3+b^3+z^3≠n*t^3)

lemma select_class {I : Type} [Fintype I] {P : I → ℕ → Prop}
    (small : ∀ i m l, m∣l → P i l → P i m)
    (every : ∀ m : ℕ, m≠0 → ∃ i : I, P i m) :
    ∃ i, ∀ m, m≠0 → P i m := by
  classical
  by_contra! bad
  choose m hn h using bad
  obtain ⟨i,hi⟩ := every (∏ j, m j) (Finset.prod_ne_zero_iff.mpr fun j _ => hn j)
  exact h i (small i _ _ (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) hi)

lemma weight_of_noncube (hn : ¬∃ k : ℤ, k^3=n) :
    ∃ p : ℕ, ¬3∣n.natAbs.factorization p := by
  by_contra! bad
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice bad
  let u : ℕ := ∏ p ∈ n.natAbs.primeFactors, p^(f p)
  have nz : n.natAbs≠0 := Int.natAbs_ne_zero.mpr (fun e => hn ⟨0,by simp [e]⟩)
  have hu : u^3=n.natAbs := by
    unfold u
    rw [←Finset.prod_pow]
    apply Eq.trans _ (Nat.prod_factorization_pow_eq_self nz)
    exact Finset.prod_congr rfl fun q _ => by rw [←pow_mul,mul_comm (f q),←hf q]
  have he : (u:ℤ)^3=(n.natAbs:ℤ) := by exact_mod_cast hu
  apply hn
  rcases Int.natAbs_eq n with e|e
  · exact ⟨u,he.trans e.symm⟩
  · exact ⟨-(u:ℤ),by linear_combination -he-e⟩

theorem missing_at (nz : n≠0) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (weight : ¬3∣n.natAbs.factorization p) : Missing n (9*n.natAbs) := by
  let d := 9*n.natAbs
  have nd : d≠0 := mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr nz)
  let : NeZero d := ⟨nd⟩
  let P := fun (i : ZMod d × ZMod d) (m : ℕ) =>
    ∃ a b z : ℤ, (a:ZMod d)=i.1 ∧ (b:ZMod d)=i.2 ∧ Patch n p a b ∧
      a^3+b^3+z^3 ≡ n [ZMOD (m:ℤ)]
  have small (i : ZMod d × ZMod d) (m l : ℕ) (h : m∣l) (e : P i l) : P i m := by
    obtain ⟨a,b,z,ha,hb,hp,he⟩ := e
    exact ⟨a,b,z,ha,hb,hp,he.of_dvd (Int.ofNat_dvd.mpr h)⟩
  have every (m : ℕ) (hm : m≠0) : ∃ i, P i m := by
    have hd : 3*n.natAbs∣d := mul_dvd_mul_right (by decide : (3:ℕ)∣9) _
    obtain ⟨x,y,z,h,he⟩ := combined_row hn p (mul_ne_zero nd hm) (dvd_mul_of_dvd_left hd m)
    exact ⟨(x,y),x,y,z,rfl,rfl,h,he.of_dvd (Int.ofNat_dvd.mpr (dvd_mul_left m d))⟩
  obtain ⟨i,hi⟩ := select_class small every
  obtain ⟨x,y,_,hx,hy,patch,_⟩ := hi 1 one_ne_zero
  refine ⟨x,y,?_,?_⟩
  · intro m hm
    obtain ⟨a,b,z,ha,hb,_,he⟩ := hi m hm
    exact ⟨a,b,z,(ZMod.intCast_eq_intCast_iff ..).mp (ha.trans hx.symm),
      (ZMod.intCast_eq_intCast_iff ..).mp (hb.trans hy.symm),he⟩
  · intro a b z t ht ha hb eq
    rw [Nat.cast_mul,Nat.cast_ofNat] at ht ha hb
    have dt := Int.prime_three.coprime_iff_not_dvd.mp
      (ht.symm.of_isCoprime_of_dvd_left (dvd_mul_of_dvd_left (by decide : (3:ℤ)∣9) _))
    exact exclusion nz weight (patch.transport ht ha hb) dt eq

/-- For every admissible noncube, integral points satisfying all
finite congruence tests cannot always be approximated by rational points. -/
theorem noncube_missing (hc : ¬∃ k : ℤ, k^3=n)
    (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) : Missing n (9*n.natAbs) := by
  obtain ⟨p,hp⟩ := weight_of_noncube hc
  exact missing_at (fun e => hc ⟨0,by simp [e]⟩) hn hp

#print axioms noncube_missing
end ThreeCubesResearch.CubicPatch
