import Dec26RationalReciprocity

/-! Consequences of the product law. Cassels's congruence at level three
persists for every rational triple integral at three. More generally, it
holds for a pair when all remaining level primes divide the third numerator
and are prime to the pair norm. -/
namespace ThreeCubesResearch.TripleReciprocity
open EisensteinResidual QuadraticAlgebra CubicLocal RamifiedSymbol

theorem nine_iff {C A : Eis} (hn : ¬3∣C.norm) (h : Value 3 C A) : 9∣C.im ↔ A=1 := by
  have hh : Ramified C A := by simpa [Value] using h
  refine ⟨RamifiedSymbol.trivial hh hn,?_⟩
  intro ha
  have he := Int.modEq_iff_dvd.mp hh.2
  simpa [ha] using he

theorem square_factor (a b : ℤ) :
    (factor a b*factor a b).im= -(a+b)*(a-b) := by
  simp [factor];ring

theorem remove_others {C : Eis} {l : List ℕ} (r : Regular (3::l) C)
    (h : Balanced (3::l) C) (k : ∀ q∈l, q≠3 ∧ (q:ℤ)∣(C*C).im) : 9∣C.im := by
  obtain ⟨f,hf,hp⟩ := h
  have h3 : ¬3∣C.norm := by simpa using (r 3 (by simp)).2
  apply (nine_iff h3 (hf 3 (by simp))).mpr
  have hl : (l.map f).prod=1 := by
    apply List.prod_eq_one
    intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    have hq' := List.mem_cons_of_mem 3 hq
    exact CubicLocal.trivial (r q hq').1 (r q hq').2 (fun he => ((k q hq).1 he).elim)
      (fun _ => (k q hq).2) (hf q hq')
  simpa only [List.map_cons,List.prod_cons,hl,mul_one] using hp

theorem tilted {n t a b z : ℤ} {l : List ℕ}
    (hd : Hard n) (ht : ¬3∣t) (eq : a^3+b^3+z^3=n*t^3)
    (hl : ∀ q∈l, Nat.Prime q ∧ q≠3 ∧ (q:ℤ)∣z)
    (hn : ((3::l).prod:ℤ)=n ∨ ((3::l).prod:ℤ)= -n)
    (cop : IsCoprime n (a^2-a*b+b^2)) : a ≡ b [ZMOD 9] := by
  have primes : ∀ q∈3::l, Nat.Prime q := by
    rw [List.forall_mem_cons]
    exact ⟨Nat.prime_three,fun q hq => (hl q hq).1⟩
  have h := homogeneous hd ht eq primes hn cop
  rw [←norm_factor] at cop
  have r := regular primes hn cop
  have hv : 9∣(factor a b).im := by
    apply remove_others r h
    intro q hq
    obtain ⟨hp,ne,hz⟩ := hl q hq
    have hq' := List.mem_cons_of_mem 3 hq
    have dv : (q:ℤ)∣((3::l).prod:ℤ) := Int.ofNat_dvd.mpr (List.dvd_prod hq')
    have dn : (q:ℤ)∣n := by rcases hn with e|e <;> rw [e] at dv <;> simpa using dv
    have dp : (q:ℤ)∣(factor a b).norm*(a+b) := by
      rw [sum_factor,show a^3+b^3=n*t^3-z^3 by linear_combination eq]
      exact dvd_sub (dvd_mul_of_dvd_left dn _) (dvd_pow hz (by decide))
    have ds := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd dp).resolve_left (r q hq').2
    rw [square_factor]
    exact ⟨ne,dvd_mul_of_dvd_left (dvd_neg.mpr ds) _⟩
  exact (Int.modEq_iff_dvd.mpr (show 9∣a-b from hv)).symm

theorem cassels {a b z t : ℤ} (ht : ¬3∣t) (eq : a^3+b^3+z^3=3*t^3) :
    a ≡ b [ZMOD 9] ∧ b ≡ z [ZMOD 9] := by
  have aux (x y w : ℤ) (he : x^3+y^3+w^3=3*t^3) : x ≡ y [ZMOD 9] := by
    have h3 : Hard 3 := by decide
    have hn := (hard_residues (scale h3 ht) he).2.2.1
    rw [norm_factor] at hn
    exact tilted (l:=[]) h3 ht he (by simp) (by decide)
      (Int.prime_three.coprime_iff_not_dvd.mpr hn)
  exact ⟨aux a b z eq,aux b z a (by linear_combination eq)⟩

end ThreeCubesResearch.TripleReciprocity
