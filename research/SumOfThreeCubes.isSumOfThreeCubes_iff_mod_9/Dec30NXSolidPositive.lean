import Dec30NXSolidWild

/-! The ramified local model and the four signed residue classes. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {d n : ℤ} {k : ℕ}

theorem parameter (h : (3*d)%9=6) (k : ℕ) :
    ∃ s x : ℤ, (3+9*d^2)*s ≡ d^2-1 [ZMOD 3^k] ∧
      2*x ≡ 1-3*s [ZMOD 3^k] ∧ (line x).norm%9=7 := by
  obtain ⟨t,e⟩ : 3∣d^2-1 := by
    obtain ⟨v,i⟩ : 3∣d+1 := by omega
    exact ⟨v*(d-1),by linear_combination (d-1)*i⟩
  have c : IsCoprime (1+3*d^2) 3 := ⟨1,-d^2,by ring⟩
  have b : IsCoprime (2:ℤ) 3 := ⟨-1,1,by decide⟩
  obtain ⟨u,f⟩ := inverse (c.pow_right (n:=k))
  obtain ⟨r,j⟩ := inverse (b.pow_right (n:=k+1))
  let s := u*t
  let x := r*(1-3*s)
  have g : 2*x ≡ 1-3*s [ZMOD 3^(k+1)] := by
    rw [show 2*x=2*r*(1-3*s) by unfold x;ring]
    simpa using j.mul_right (1-3*s)
  refine ⟨s,x,?_,g.of_dvd (pow_dvd_pow _ (Nat.le_succ _)),?_⟩
  · rw [show (3+9*d^2)*s= ((1+3*d^2)*u)*(3*t) by unfold s;ring,e]
    simpa using f.mul_right (3*t)
  have l := (g.of_dvd (dvd_pow_self _ (by omega : k+1≠0))).dvd
  obtain ⟨a,w⟩ : 3∣x-2 := by omega
  have y : (line x).norm=7+9*(3*a+3*a^2) := by
    rw [line_formula]
    rw [show x=3*a+2 by omega]
    ring
  omega

theorem sixth (h : n%9=6) (w : k≠0) : Seed n (3^k) := by
  obtain ⟨d,rfl⟩ : 3∣n := by omega
  obtain ⟨s,x,i,g,b⟩ := parameter h k
  obtain ⟨z,j⟩ := at_root (at_sign (n:=3*d-(line x).norm) (by omega)) k
  have a : ¬3∣z := by
    intro t
    have l := (j.of_dvd (dvd_pow_self _ w)).dvd_iff.mp (dvd_pow t (by decide))
    omega
  exact from_image Int.prime_three k (pow_not a (by decide))
    (pow_not (unit_three_line x) (by decide)) j (wild_image h g i)

def Positive (n : ℤ) : Prop := n%9=0 ∨ n%9=1 ∨ n%9=2 ∨ n%9=6

theorem positive (h : Positive n) : Inputs n := by
  intro p hp k w
  by_cases q : (p:ℤ)∣3
  · have z : p=3 := by
      have t : p∣3 := by exact_mod_cast q
      exact (Nat.dvd_prime Nat.prime_three).mp t |>.resolve_left hp.out.ne_one
    subst p
    rw [show ((3:ℕ):ℤ)=3 by rfl]
    rcases h with i|i|i|i
    · exact first_three (.inl i) w
    · exact second_three i k
    · exact first_three (.inr i) w
    exact sixth i w
  exact away_seed q _ w

#check positive
#print axioms sixth
#print axioms positive

end Solid

end ThreeCubesResearch.NX
