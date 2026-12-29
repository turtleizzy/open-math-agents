import Dec29RadixCofinite
import Mathlib.NumberTheory.Primorial

/-! A single short residue at an arbitrary depth for each of an unbounded set of indices suffices. -/
namespace ThreeCubesResearch.Radix

open XS

variable {n : ℤ} {x y z : Digits 2}

def Allowed (k : ℕ) (w : ℤ) : Prop :=
  (primorial k:ℤ)^2 ∣ w-(primorial k:ℤ)

theorem Allowed.weights {k p : ℕ} {w : ℤ} (h : Allowed k w) (hp : p.Prime)
    (le : p ≤ k) : Weights p 1 w := by
  have a : (p:ℤ) ∣ (primorial k:ℤ) := Int.natCast_dvd_natCast.mpr (hp.dvd_primorial_iff.mpr le)
  have b : (p:ℤ)^2 ∣ w-(primorial k:ℤ) := (pow_dvd_pow_of_dvd a _).trans h
  refine ⟨(Nat.prime_iff_prime_int.mp hp).not_dvd_one,
    (dvd_sub_left a).mp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans b),?_⟩
  intro e
  have g := (dvd_sub_right e).mp b
  have d : p*p ∣ primorial k := by rw [pow_two] at g;exact_mod_cast g
  exact hp.not_isUnit (squarefree_primorial k p d)

def Small (k : ℕ) (x y : Digits 2) : Prop :=
  ∃ (r : ℕ) (w h : ℤ), Allowed k w ∧
    (2:ℤ)^r ∣ x.val r^2+w*y.val r^2-h ∧ (k:ℤ)*(1+|w| +|h|)<2^r

theorem sparse (n : ℤ) :
    Represented n ↔ ∃ x y z : Digits 2, Accurate x y z n ∧
       ∀ K : ℕ, ∃ k ≥ K, Small k x y := by
  constructor
  · rintro ⟨a,b,c,h⟩
    refine ⟨_,_,_,constant_accurate 2 h,?_⟩
    intro k
    let w := (primorial k:ℤ)
    let v := a^2+w*b^2
    obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt ((k:ℤ)*(1+|w| +|v|)) (by decide : (1:ℤ)<2)
    exact ⟨k,le_rfl,r,w,v,by simp [Allowed,w],by simp [constant,v],hr⟩
  rintro ⟨x,y,z,acc,h⟩
  by_contra hn
  obtain ⟨p,H,hp,_,pos,bad⟩ := obstruction hn acc
  obtain ⟨k,hk,r,w,v,ok,d,lt⟩ := h (p+H.natAbs)
  have le : H ≤ k := by omega
  have g := bad r 1 w v (ok.weights hp (by omega)) (by simpa using d)
  simp only [abs_one] at g
  exact lt.not_ge (g.trans (mul_le_mul_of_nonneg_right le
    (add_nonneg (add_nonneg zero_le_one (abs_nonneg _)) (abs_nonneg _))))

#print axioms Allowed.weights
#print axioms sparse

end ThreeCubesResearch.Radix
