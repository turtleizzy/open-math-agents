import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

namespace A167485

/-- Binary modular powering with explicit recursion depth. -/
def modPower (a n e : ℕ) : ℕ → ℕ
  | 0 => 1
  | fuel+1 =>
    if e = 0 then 1 else
      let x := modPower a n (e/2) fuel
      (x*x*(if e%2=0 then 1 else a)) % n

lemma modPower_cast (a n e fuel : ℕ) (he : e < 2^fuel) :
    (modPower a n e fuel : ZMod n) = (a : ZMod n)^e := by
  induction fuel generalizing e with
  | zero =>
    have : e=0 := by simp at he;omega
    simp [modPower,this]
  | succ k ih =>
    rw [modPower]
    split
    · rename_i hz; simp [hz]
    have hdiv : e/2 < 2^k := by rw [pow_succ] at he; omega
    rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,ih _ hdiv]
    split
    · rename_i hp
      rw [Nat.cast_one,mul_one,←pow_add]
      congr 1;omega
    · rename_i hp
      rw [←pow_add,←pow_succ]
      congr 1;omega

private def factorProduct (factors : List (ℕ × ℕ)) :=
  (factors.map (fun (q,e) => q^e)).prod

private lemma prime_factor_mem (L : List (ℕ × ℕ)) {q : ℕ} (hq : q.Prime)
    (hprime : ∀ f ∈ L, f.1.Prime) (hdiv : q ∣ factorProduct L) :
    ∃ f ∈ L, f.1=q := by
  induction L with
  | nil =>
    simp [factorProduct] at hdiv
    exact (hq.ne_one hdiv).elim
  | cons f fs ih =>
    change q ∣ f.1^f.2 * factorProduct fs at hdiv
    rcases hq.dvd_mul.mp hdiv with hd | ht
    · have h := (Nat.prime_dvd_prime_iff_eq hq (hprime _ (by simp))).mp (hq.dvd_of_dvd_pow hd)
      exact ⟨f,by simp,h.symm⟩
    · obtain ⟨g,hg,he⟩ := ih (fun f hf => hprime f (by simp [hf])) ht
      exact ⟨g,by simp [hg],he⟩

def rowOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (1 < p ∧ p < 2^80 ∧ factorProduct fs = p-1 ∧ modPower a p (p-1) 80 % p = 1) &&
    fs.all fun f => decide (modPower a p ((p-1)/f.1) 80 % p ≠ 1)

theorem row_sound {p a : ℕ} {fs : List (ℕ × ℕ)}
    (h : List.Forall (fun f : ℕ × ℕ => f.1.Prime) fs)
    (hc : rowOK p a fs = true) : p.Prime := by
  obtain ⟨hb, hf⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hp,hlim,hprod,hpow⟩ := of_decide_eq_true hb
  apply lucas_primality p (a:ZMod p)
  · calc
      (a:ZMod p)^(p-1) = (modPower a p (p-1) 80 : ℕ) := (modPower_cast a p (p-1) 80 (by omega)).symm
      _ = ((1:ℕ):ZMod p) := (ZMod.natCast_eq_natCast_iff' _ 1 p).mpr
        (by simpa only [Nat.mod_eq_of_lt hp] using hpow)
      _ = 1 := Nat.cast_one
  · intro q hq hd he
    obtain ⟨f, hmem, hfq⟩ := prime_factor_mem fs hq (List.forall_iff_forall_mem.mp h) (hprod.symm ▸ hd)
    have hne := of_decide_eq_true (List.all_eq_true.mp hf f hmem)
    rw [hfq] at hne
    have hcast : ((modPower a p ((p-1)/q) 80 : ℕ):ZMod p) = ((1:ℕ):ZMod p) := calc
      _ = (a:ZMod p)^((p-1)/q) := modPower_cast a p ((p-1)/q) 80 ((Nat.div_le_self ..).trans_lt (by omega))
      _ = 1 := he
      _ = _ := Nat.cast_one.symm
    apply hne
    simpa [Nat.mod_eq_of_lt hp] using (ZMod.natCast_eq_natCast_iff' _ 1 p).mp hcast

end A167485
