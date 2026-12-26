import Dec26SplitSymbol
import Dec26RamifiedSymbol

/-! Cubic character values at all rational primes, including three. -/
namespace ThreeCubesResearch.CubicLocal
open EisensteinResidual CubicJacobi CubicFrobenius PrimeImage

def Value (q : ℕ) (C A : Eis) : Prop :=
  if q=3 then RamifiedSymbol.Ramified C A
  else if q%3=1 then SplitSymbol.Split q C A
  else InertSymbol.Symbol q C A

variable {C D A B : Eis} {q : ℕ}

theorem mul (h : Value q C A) (k : Value q D B) : Value q (C*D) (A*B) := by
  unfold Value at *
  split_ifs at *
  · exact RamifiedSymbol.mul h k
  · exact SplitSymbol.mul h k
  · exact InertSymbol.mul h k

theorem conj (h : Value q C A) : Value q (star C) (star A) := by
  unfold Value at *
  split_ifs at *
  · exact RamifiedSymbol.conj h
  · exact SplitSymbol.conj h
  · exact InertSymbol.conj h

theorem inert (hp : q.Prime) (h : q≠3) (s : q%3≠1) : InertSymbol.Inert q := by
  have h0 : q%3 ≠ 0 := fun he => h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.dvd_of_mod_eq_zero he)).symm
  exact ⟨hp,by omega⟩

theorem scalar (hp : q.Prime) (hn : ¬(q:ℤ)∣C.norm) (hi : C.im=0) : Value q C 1 := by
  let : Fact q.Prime := ⟨hp⟩
  unfold Value
  split_ifs with h s
  · exact RamifiedSymbol.scalar hi
  · exact SplitSymbol.real s hn (hi.symm ▸ dvd_zero _)
  · exact InertSymbol.real (inert hp h s) hn (hi.symm ▸ dvd_zero _)

theorem trivial (hp : q.Prime) (hn : ¬(q:ℤ)∣C.norm)
    (h3 : q=3 → 9∣C.im) (hi : q≠3 → (q:ℤ)∣(C*C).im)
    (hv : Value q C A) : A=1 := by
  let : Fact q.Prime := ⟨hp⟩
  unfold Value at hv
  split_ifs at hv with h s
  · exact RamifiedSymbol.trivial hv (by subst q;simpa using hn) (h3 h)
  · exact SplitSymbol.trivial s hn (hi h) hv
  · exact InertSymbol.trivial (inert hp h s) hn (hi h) hv

theorem at_two (hv : Value 2 C 1) : 2∣C.im := InertSymbol.parity (by simpa [Value] using hv)

theorem jacobi {p : ℕ} [Fact p.Prime] (sp : p%3=1) (hp : q.Prime) (ne : p≠q)
    {χ : MulChar (ZMod p) Eis} (ho : orderOf χ=3) :
    Value q (jacobiSum χ χ) (χ q) := by
  let : Fact q.Prime := ⟨hp⟩
  unfold Value
  split_ifs with h s
  · subst q
    simpa using RamifiedSymbol.jacobi sp ho
  · exact SplitSymbol.jacobi ne s ho
  · have iq := inert hp h s
    exact ⟨char_cube ho (separated ne),fun f => reciprocity ne iq.2 f ho⟩

end ThreeCubesResearch.CubicLocal
