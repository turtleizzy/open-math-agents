import Mathlib

/-! Congruence roots of the two linear forms n and n+h, and their counts
on a finite interval. -/
namespace A399669.Gap
open Finset

def code (h n : ℕ) := n*(n+h)

noncomputable def roots (h d : ℕ) := Nat.card {z : ZMod d // z*(z+h)=0}

private theorem roots_eq_filter (h d : ℕ) [NeZero d] :
    roots h d=(Finset.univ.filter fun x : ZMod d => x*(x+h)=0).card := by
  classical
  rw [roots,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem roots_mul (h : ℕ) {m n : ℕ} (hc : m.Coprime n) :
    roots h (m*n)=roots h m*roots h n := by
  let e := ZMod.chineseRemainder hc
  let P (x : ZMod m) := x*(x+h)=0
  let Q (x : ZMod n) := x*(x+h)=0
  have he (x : ZMod (m*n)) : x*(x+h)=0 ↔ P (e x).1 ∧ Q (e x).2 := by
    rw [←e.injective.eq_iff,map_zero,map_mul,map_add,map_natCast]
    exact Prod.ext_iff
  let E := (Equiv.subtypeEquiv e.toEquiv he).trans (Equiv.subtypeProdEquivProd (p:=P) (q:=Q))
  exact (Nat.card_congr E).trans (Nat.card_prod _ _)

theorem roots_prime {p h : ℕ} (hp : p.Prime) (hn : ¬p∣h) : roots h p=2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn0 : (h:ZMod p)≠0 := ((ZMod.natCast_eq_zero_iff ..).not).2 hn
  have he : (Finset.univ.filter fun x : ZMod p => x*(x+h)=0) = {0,-(h:ZMod p)} := by
    ext x
    simp [add_eq_zero_iff_eq_neg]
  rw [roots_eq_filter,he,Finset.card_pair (by simpa using hn0)]

noncomputable def rho (h : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => (roots h d:ℝ)/d,by simp⟩

theorem rho_mul (h : ℕ) : (rho h).IsMultiplicative := by
  constructor
  · have h1 : roots h 1=1 := by
      rw [roots_eq_filter]
      have : ∀ x : ZMod 1,x*(x+h)=0 := fun _ => Subsingleton.elim ..
      simp [this]
    simp [rho,h1]
  · intro m n hc
    change (roots h (m*n):ℝ)/((m*n:ℕ):ℝ)=_
    rw [roots_mul h hc]
    change ((roots h m*roots h n:ℕ):ℝ)/((m*n:ℕ):ℝ)=((roots h m:ℝ)/m)*((roots h n:ℝ)/n)
    push_cast
    rw [mul_div_mul_comm]

theorem rho_prime {p h : ℕ} (hp : p.Prime) (hn : ¬p∣h) : rho h p=2/(p:ℝ) := by
  change (roots h p:ℝ)/_ = _
  rw [roots_prime hp hn]
  norm_num

private lemma count_roots (h d : ℕ) [NeZero d] :
    Nat.count (fun n => d ∣ code h n) d=roots h d := by
  rw [Nat.count_eq_card_filter_range,roots_eq_filter]
  apply Finset.card_bij' (fun (n : ℕ) _ => (n:ZMod d)) (fun (z : ZMod d) _ => z.val)
  · intro n hn
    exact mem_filter.2 ⟨mem_univ _,by
      simpa [code] using (ZMod.natCast_eq_zero_iff (code h n) d).2 (mem_filter.1 hn).2⟩
  · intro z hz
    exact mem_filter.2 ⟨mem_range.2 (ZMod.val_lt z),(ZMod.natCast_eq_zero_iff ..).1
      (by simpa [code] using (mem_filter.1 hz).2)⟩
  · intro n hn
    simpa [ZMod.val_natCast] using Nat.mod_eq_of_lt (mem_range.1 (mem_filter.1 hn).1)
  · intro z _
    simp

/-- All complete periods have the exact root count. The remaining incomplete
period costs at most one modulus in absolute error. -/
theorem interval_error (h N d : ℕ) [NeZero d] :
    |(((range N).filter fun n => d ∣ code h n).card:ℝ)-rho h d*N| ≤ d := by
  let F (n : ℕ) := d ∣ code h n
  have periodic (a k : ℕ) : F (a+k*d) ↔ F a := by
    rw [show F (a+k*d) ↔ ((code h (a+k*d):ℕ):ZMod d)=0 from (ZMod.natCast_eq_zero_iff ..).symm,
      show F a ↔ ((code h a:ℕ):ZMod d)=0 from (ZMod.natCast_eq_zero_iff ..).symm]
    simp [code]
  have blocks (k : ℕ) : Nat.count F (k*d)=k*roots h d := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hf : Nat.count (fun i => F (i+d)) (k*d)=Nat.count F (k*d) := by
        simp only [Nat.count_eq_card_filter_range]
        congr 1
        exact filter_congr (fun i _ => by simpa using periodic i 1)
      rw [Nat.succ_mul,Nat.count_add' _ _ _,hf,ih,show Nat.count F d=roots h d from count_roots ..,Nat.succ_mul]
  let k := N/d
  let c := roots h d
  have hd : 0<d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hlow : k*d≤N := Nat.div_mul_le_self N d
  have hhigh : N<(k+1)*d := (Nat.div_lt_iff_lt_mul hd).1 (by dsimp [k];omega)
  have hlo := Nat.count_monotone F hlow
  have hup := Nat.count_monotone F hhigh.le
  rw [blocks] at hlo hup
  change k*c≤Nat.count F N at hlo
  change Nat.count F N≤(k+1)*c at hup
  have hc : c≤d := by rw [show c=Nat.count F d from (count_roots ..).symm]; exact Nat.count_le _
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hlow' : (k:ℝ)*d≤N := by exact_mod_cast hlow
  have hhigh' : (N:ℝ)≤(k+1:ℝ)*d := by exact_mod_cast hhigh.le
  have hlo' : (k:ℝ)*c≤(Nat.count F N:ℝ) := by exact_mod_cast hlo
  have hup' : (Nat.count F N:ℝ)≤(k+1:ℝ)*c := by exact_mod_cast hup
  have hc' : (c:ℝ)≤d := by exact_mod_cast hc
  have hr : 0≤(c:ℝ)/d := by positivity
  have h1 := mul_le_mul_of_nonneg_left hlow' hr
  have h2 := mul_le_mul_of_nonneg_left hhigh' hr
  have e (t : ℝ) : (c:ℝ)/d*(t*d)=t*c := by field_simp
  rw [e] at h1 h2
  rw [← Nat.count_eq_card_filter_range]
  change |(Nat.count F N:ℝ)-(c:ℝ)/d*N|≤d
  exact abs_le.2 ⟨by linarith,by linarith⟩

end A399669.Gap
#print axioms A399669.Gap.roots_mul
#print axioms A399669.Gap.interval_error
