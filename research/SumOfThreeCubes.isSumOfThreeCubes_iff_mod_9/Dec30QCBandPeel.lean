import Dec30QCBandStep

/-! Peeling bounded prime factors preserves each observable down to a modulus controlled by its height. -/
namespace ThreeCubesResearch.QC

namespace Band
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter
variable {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Bound (S : Finset ℕ) (a : ℕ) := 0 < a ∧ ∀ p ∈ S, p ≤ a

theorem Bound.exists (S : Finset ℕ) (p : ℕ) : ∃ a, p ≤ a ∧ Bound S a := by
  refine ⟨max (p+1) (S.sup id),le_trans (Nat.le_succ p) (le_max_left ..),
    (Nat.zero_lt_succ _).trans_le (le_max_left ..),?_⟩
  exact fun j h => (Finset.le_sup (f:=id) h).trans (le_max_right ..)

theorem Supported.split (w : Supported S q) (e : q ≠ 1) :
    ∃ r p, q=r*p ∧ Supported S r ∧ p ∈ S ∧ p.Prime ∧ r < q := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd e
  have m := w.cover p hp d
  obtain ⟨r,k⟩ := d
  have z : q=r*p := k.trans (mul_comm ..)
  have y := w.down (show r ∣ q from z.symm ▸ dvd_mul_right _ _)
  exact ⟨r,p,z,y,m,hp,
    (lt_mul_of_one_lt_right y.pos hp.one_lt).trans_eq z.symm⟩

theorem peel (row : Row n T) (g : Growth T C) (b : Bound S a)
    (w : Supported S q) (z : v ≠ 0) (u : Seven.parallel q v (T q)) :
    ∃ r, Supported S r ∧ (r:ℤ)^2 ≤ cut C a*a^2*sz v^3 ∧ dot v (T q)=dot v (T r) := by
  have ap := b.1
  have kp := cut_pos g.pos ap
  have vp := sz_pos z
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases e : (q:ℤ)^2 ≤ cut C a*a^2*sz v^3
    · exact ⟨q,w,e,rfl⟩
    have ne : q ≠ 1 := by
      intro l
      apply e
      rw [l,Nat.cast_one,one_pow]
      have t : 0 < cut C a*a^2*sz v^3 := by positivity
      omega
    obtain ⟨r,p,h,y,f,hp,lt⟩ := w.split ne
    have d : r ∣ q := by rw [h];exact dvd_mul_right _ _
    have low := align u d (row.compatible _ _ y.pos w.pos d)
    obtain ⟨j,k,t,x⟩ := ih r lt y low
    refine ⟨j,k,t,Eq.trans ?_ x⟩
    have sm : cut C a*sz v^3 < (r:ℤ)^2 := by
      by_contra! bad
      apply e
      rw [h,Nat.cast_mul,mul_pow,show cut C a*a^2*sz v^3=cut C a*sz v^3*a^2 by ring]
      exact mul_le_mul bad (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast b.2 p f : (p:ℤ) ≤ a) _) (by positivity) (by positivity)
    rw [h]
    simpa using step row g y.pos (by decide : 0 < (1:ℕ)) hp.pos (b.2 p f)
      (by simpa using sm) low

#print axioms Bound.exists
#print axioms Supported.split
#print axioms peel
end
end Band

end ThreeCubesResearch.QC
