import Dec29SwitchTower
import Dec29SwitchPlane

/-! A denominator prime is inconsistent with a compatible family pinned below the indicated exponent. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier

variable {n D : ℤ} {A : Vec} {E p : ℕ} {T : ℕ → Vec}

theorem no_bad (f : Fixed n D A E T) (b : Bad D A E p) (h : Pinned D A T) : False := by
  let u := p^E
  let L := (u:ℤ)^296255
  have e := f.pos
  have y := b.prime.one_lt
  have up : 1< u := Nat.one_lt_pow e.ne' y
  have lp : 1≤ L := one_le_pow₀ (show 1≤(u:ℤ) by omega)
  obtain ⟨C,K,t,l,g⟩ := constants E lp
  obtain ⟨N,z⟩ := forbidden f b h K
  obtain ⟨M,v⟩ := atPlane f b h
  let w (k : ℕ) := multipleAt E ((u^k)^592510)
  let J := count E
  let s := N+M+E+J+J.factorial+6
  have wp (k : ℕ) : 0< w k := by unfold w multipleAt;positivity
  have dv (k : ℕ) : (u^k)^592510∣w k := dvd_mul_left _ _
  apply tower f b.prime (show u=p^E by rfl) up s wp dv
  intro k hk
  have a : s≤ u^k := hk.trans (Nat.lt_pow_self up).le
  have r : s≤(u^k)^592510 := by
    apply a.trans
    exact pow_le_pow_right₀ (by omega : 1≤ u^k) (by decide : 1≤592510) |>.trans' (pow_one _).symm.le
  unfold s J at a r hk
  have q : (u^k)^592510=p^(E*(k*592510)) := by unfold u;rw [←pow_mul,←pow_mul]
  have c := v _ (by omega) _ q
  have wv : Avoid A (T (w k)) E (u^k) K := z _ (by omega) _ q _ (wp k) (dv k) c
  have pow : u^k=(p^k)^E := by unfold u;rw [←pow_mul,←pow_mul,mul_comm E]
  exact rigid c wv t e (by omega) (Nat.one_lt_pow (by omega) y)
    pow (by omega) (by omega) (by omega) l g

#print axioms no_bad

end ThreeCubesResearch.Switch
