import Dec27CRPencilSmall

/-! A whole residue class of projective slopes passes all local tests
at a given nonzero admissible level. -/
namespace ThreeCubesResearch.CRPencil
open SumOfThreeCubes

def mark (n : ℤ) (p : ℕ) : ℤ :=
  if p=3 then (if 9∣n then 2 else 0) else if (p:ℤ)∣n then 1 else 0

variable {u v n b : ℤ} {p : ℕ}

theorem scalar (hn : n≠0) :
    ∃ b : ℤ, ∀ p : ℕ, p.Prime → (p:ℤ)∣42*n → b ≡ mark n p [ZMOD p] := by
  let Q (p : ℕ) (x : ℤ) := x ≡ mark n p [ZMOD p]
  obtain ⟨x,P,_,_,h⟩ := CRSplit.patch (42*n).natAbs Q
    (fun p _ _ => ⟨mark n p,1,fun _ e => by simpa [Q] using e⟩)
  refine ⟨x+P*0,?_⟩
  intro p hp d
  have dv : p∣(42*n).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr d
  exact h 0 p hp (Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero (by decide) hn)) dv)

theorem marked (h : IsCoprime u v) (hp : p.Prime) (d : (p:ℤ)∣42*n)
    (s : v ≡ mark n p*u [ZMOD p]) (ok : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (j : ℕ) : At u v n p j := by
  obtain ⟨z,e,g⟩ := inverse h s
  by_cases h3 : p=3
  · subst p
    exact three (by simpa using e) (by simpa [mark] using g) ok j
  by_cases dn : (p:ℤ)∣n
  · exact level hp h3 dn e (by simpa [mark,h3,dn] using g) j
  have dp : p∣42 := by
    exact_mod_cast ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd d).resolve_right dn
  have bound := Nat.le_of_dvd (by decide : 0<42) dp
  have q : ∀ i : Fin 43, i.val.Prime → i.val∣42 → i.val≠3 → i.val=2 ∨ i.val=7 := by decide
  exact unit_small (q ⟨p,by omega⟩ hp dp h3) dn e (by simpa [mark,h3,dn] using g) j

theorem necessary (r : CRMixed.LocalPairs (F u v) n) :
    ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  obtain ⟨k,l,g,_⟩ := r 3 Nat.prime_three 2
  have e : F u v k l ≡ n [ZMOD 9] := by norm_num at g;exact g
  have t := mod_9_of_isSumOfThreeCubes (F u v k l) ⟨u*k,v*k+l,l,rfl⟩
  exact fun h => t (h.imp (Int.ModEq.trans e) (Int.ModEq.trans e))

theorem class_iff (hn : n≠0) :
    ∃ b : ℤ, ∀ u v : ℤ, IsCoprime u v → v ≡ b*u [ZMOD 42*n] →
      (CRMixed.LocalPairs (F u v) n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) := by
  obtain ⟨b,hb⟩ := scalar hn
  refine ⟨b,?_⟩
  intro u v h s
  refine ⟨necessary,?_⟩
  intro ok
  apply (criterion h hn).mpr
  intro p hp d
  exact marked h hp d ((s.of_dvd d).trans ((hb p hp d).mul_right u)) ok _

theorem primitive_moduli (h : IsCoprime u v) (hn : n≠0) :
    Test u v n ↔ ∀ M : ℕ, 0<M → ∀ H : ℤ, ∃ k l : ℤ, H<k ∧ H<l ∧ IsCoprime k l ∧
      F u v k l ≡ n [ZMOD M] ∧ Compress.Primitive (u*k) (v*k+l) l := by
  rw [←criterion h hn]
  constructor
  · intro r M hm H
    obtain ⟨k,l,s,t,g,e⟩ := r.combine respects M hm H
    exact ⟨k,l,s,t,g,e,(primitive h).mpr g⟩
  intro r p hp j
  obtain ⟨k,l,_,_,g,e,_⟩ := r (p^j) (pow_pos hp.pos _) 0
  exact ⟨k,l,by simpa using e,fun d f =>
    (Nat.prime_iff_prime_int.mp hp).not_isUnit (g.isUnit_of_dvd' d f)⟩

#print axioms class_iff
#print axioms primitive_moduli
end ThreeCubesResearch.CRPencil
