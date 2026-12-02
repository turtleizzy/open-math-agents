import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! Binary modular powering and a list form of the Lucas primality criterion
for the finite catalog of prime-valued cubic directions. -/
namespace ThreeCubesResearch.InteriorPrimeLucas
def binaryPower (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, k =>
    let w := binaryPower p a n (k/2)
    (w*w*(if k%2=0 then 1 else a))%p

theorem binaryPower_correct (p a n k : ℕ) [NeZero p] (h : k<2^n) :
    ((binaryPower p a n k : ℕ) : ZMod p) = (a:ZMod p)^k := by
  induction n generalizing k with
  | zero => have : k=0 := by simpa using h
            subst k;simp [binaryPower]
  | succ n ih =>
    have h2 : k/2<2^n := by rw [pow_succ] at h;omega
    simp only [binaryPower,ZMod.natCast_mod,Nat.cast_mul,ih (k/2) h2]
    by_cases even : k%2=0
    · rw [if_pos even,Nat.cast_one,mul_one,←pow_add]
      congr 1;omega
    · rw [if_neg even,←pow_add,←pow_succ]
      congr 1;omega

private theorem prime_mem {q : ℕ} (hq : q.Prime) (f : List ℕ)
    (pr : ∀ x∈f, Nat.Prime x) (dv : q∣f.prod) : q∈f := by
  induction f with
  | nil => exact (hq.not_dvd_one dv).elim
  | cons a f ih =>
    rcases hq.dvd_mul.mp (by simpa using dv : q∣a*f.prod) with ra|rf
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (pr a (by simp))).mp ra))
    · exact List.mem_cons.mpr (.inr (ih (fun x hx => pr x (by simp [hx])) rf))

def nonunitTest (p a n x : ℕ) : Bool :=
  ((binaryPower p a n ((p-1)/x))%p != 1%p)

theorem certify (p a n : ℕ) [NeZero p] (fs : List ℕ)
    (height : p-1<2^n) (factorization : fs.prod=p-1)
    (prime : ∀ x∈fs, Nat.Prime x)
    (fermat : binaryPower p a n (p-1)=1)
    (smaller : fs.all (nonunitTest p a n)) : p.Prime := by
  apply lucas_primality p (a:ZMod p)
  · rw [←binaryPower_correct p a n _ height,fermat,Nat.cast_one]
  · intro q hq divide
    have member := prime_mem hq fs prime (factorization ▸ divide)
    have non := of_decide_eq_true (show decide ((binaryPower p a n ((p-1)/q))%p≠1%p)=true by
      simpa [nonunitTest] using List.all_eq_true.mp smaller q member)
    rw [←binaryPower_correct p a n _ ((Nat.div_le_self ..).trans_lt height)]
    intro eq
    apply non
    have ev := congrArg ZMod.val eq
    simpa only [ZMod.val_natCast,←Nat.cast_one (R:=ZMod p)] using ev

#print axioms certify
end ThreeCubesResearch.InteriorPrimeLucas
