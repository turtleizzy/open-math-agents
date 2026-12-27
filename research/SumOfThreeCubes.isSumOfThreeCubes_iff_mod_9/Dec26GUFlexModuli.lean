import Dec26GUFlexMoving
import Dec26PatchCRT
import QuadraticIntegralPairFibers

/-! Admissibility suffices for approximation by quarter-cube bands in
every progression. The local result supplies the initial congruence. -/
namespace ThreeCubesResearch.GUFlex.Moving
open QuadraticIntegralPairFibers

variable {p : ℕ} {n M x y z G H s m : ℤ}

theorem start_at_prime (hp : p.Prime) (h₄ : n%9≠4) (h₅ : n%9≠5) (e : ℕ) :
    ∃ X Z : ℤ, (X:ZMod p)≠0 ∧
      X^3+(pairSum n-X)^3+Z^3 ≡ n [ZMOD (p:ℤ)^e] := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,w,h⟩ := everywhere n h₄ h₅ p
  let red : ℤ_[p] →+* ZMod (p^e) := PadicInt.toZModPow e
  let X : ℤ := (red u).val
  let Z : ℤ := (red w).val
  have hx : (X : ZMod (p^e))=red u := by simp [X]
  have hz : (Z : ZMod (p^e))=red w := by simp [Z]
  have ex : X^3+(pairSum n-X)^3+Z^3 ≡ n [ZMOD (p:ℤ)^e] := by
    rw [←Int.natCast_pow,←ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [hx,hz]
    simpa only [map_pow,map_sub,map_intCast,map_add] using congrArg red h
  by_cases ne : (X:ZMod p)≠0
  · exact ⟨X,Z,ne,ex⟩
  have he := not_not.mp ne
  refine ⟨pairSum n-X,Z,?_,?_⟩
  · rw [Int.cast_sub,he,sub_zero]
    rcases unit_sum n with h|h <;> simp [h]
  · rw [sub_sub_cancel,add_comm ((_ - X)^3)]
    exact ex

theorem seed (hm : 0<M) (h₄ : n%9≠4) (h₅ : n%9≠5) :
    ∃ X Z : ℤ, IsCoprime X (2*M) ∧
      X^3+(pairSum n-X)^3+Z^3 ≡ n [ZMOD M] := by
  let N := (2*M).natAbs
  have hN : N≠0 := Int.natAbs_ne_zero.mpr (by positivity)
  have rows (q : ℕ) : ∃ a c : ℤ, q∈N.primeFactors → (a:ZMod q)≠0 ∧
      a^3+(pairSum n-a)^3+c^3 ≡ n [ZMOD (q:ℤ)^(N.factorization q+2)] := by
    by_cases hq : q∈N.primeFactors
    · obtain ⟨a,c,h⟩ := start_at_prime (Nat.prime_of_mem_primeFactors hq) h₄ h₅ (N.factorization q+2)
      exact ⟨a,c,fun _ => h⟩
    exact ⟨0,0,fun h => (hq h).elim⟩
  choose a c he using rows
  obtain ⟨X,hx⟩ := CubicPatch.combine N a
  obtain ⟨Z,hz⟩ := CubicPatch.combine N c
  refine ⟨X,Z,?_,?_⟩
  · apply IsCoprime.symm
    apply Int.isCoprime_iff_nat_coprime.mpr
    apply Nat.coprime_of_dvd
    intro q hq hd
    have h := Nat.mem_primeFactors.mpr ⟨hq,hd,hN⟩
    have d : (q:ℤ)∣(q:ℤ)^(N.factorization q+2) := dvd_pow (dvd_refl _) (by omega)
    rw [←Int.natCast_dvd]
    intro dv
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
    rw [(ZMod.intCast_eq_intCast_iff ..).mpr ((hx q h).of_dvd d)] at h'
    exact (he q h).1 h'
  · have hd : M∣(N:ℤ) := by
      rw [show (N:ℤ)=2*M by unfold N;rw [Int.natCast_natAbs,abs_of_pos (by positivity)]]
      exact dvd_mul_left _ _
    apply Int.ModEq.of_dvd hd
    apply CubicPatch.reassemble hN
    intro q h
    have hr := (Int.ModEq.refl (pairSum n)).sub (hx q h)
    exact ((((hx q h).pow 3).add (hr.pow 3)).add ((hz q h).pow 3)).trans (he q h).2

theorem Band.modEq (b : Band M x y z G H s m) (h : x^3+y^3+z^3 ≡ n [ZMOD M]) :
    m ≡ n [ZMOD M] := by
  obtain ⟨_,_,_,hx,hy,hz,_,rfl⟩ := b.rep
  exact (((hx.pow 3).add (hy.pow 3)).add (hz.pow 3)).trans h

theorem all_moduli (hm : 0<M) (h₄ : n%9≠4) (h₅ : n%9≠5) :
    ∃ x y z G : ℤ, 0<G ∧ ∀ H : ℤ, 0≤H →
      ∃ r m t l : ℤ, Band M x y z G H r m ∧ Band M x y z G H t l ∧
        m ≡ n [ZMOD M] ∧ l ≡ n [ZMOD M] ∧ (4*m-r^3)*(4*l-t^3)<0 := by
  obtain ⟨X,Z,cp,eq⟩ := seed hm h₄ h₅
  obtain ⟨G,hg,rows⟩ := prescribed hm cp (pairSum n-X) Z
  refine ⟨X,pairSum n-X,Z,G,hg,fun H hh => ?_⟩
  obtain ⟨r,m,t,l,b,c,h⟩ := rows H hh
  exact ⟨r,m,t,l,b,c,b.modEq eq,c.modEq eq,h⟩

#print axioms all_moduli
end ThreeCubesResearch.GUFlex.Moving
