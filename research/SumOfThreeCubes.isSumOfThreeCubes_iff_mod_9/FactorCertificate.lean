module
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LucasPrimality
public import CubicCharacter

namespace ThreeCubesResearch.FactorCertificate

@[expose] public def product : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q,e)::xs => q^e * product xs

@[expose] public def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | (q,_)::xs => q.Prime ∧ AllPrime xs

public theorem mem_of_dvd {p : ℕ} (hp : p.Prime) {xs : List (ℕ×ℕ)}
    (h : AllPrime xs) (hd : p∣product xs) : p∈xs.map Prod.fst := by
  induction xs with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons a xs ih =>
    rcases a with ⟨q,e⟩
    rcases hp.dvd_mul.mp hd with hq|hs
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp h.1).mp (hp.dvd_of_dvd_pow hq)))
    · exact List.mem_cons.mpr (.inr (ih h.2 hs))

public theorem prime_of_certificate (p a : ℕ) (xs : List (ℕ×ℕ)) (h : AllPrime xs)
    (hv : p-1=product xs) (h0 : CubicCharacter.fast (a:ZMod p) (p-1)=1)
    (h1 : (xs.map Prod.fst).all (fun q => decide (CubicCharacter.fast (a:ZMod p) ((p-1)/q)≠1))=true) :
    p.Prime := by
  apply lucas_primality p (a:ZMod p)
  · simpa only [CubicCharacter.fast_eq] using h0
  · intro q hq hd
    obtain hm := mem_of_dvd hq h (hv ▸ hd)
    have e := of_decide_eq_true (List.all_eq_true.mp h1 q hm)
    simpa only [CubicCharacter.fast_eq] using e

end ThreeCubesResearch.FactorCertificate
