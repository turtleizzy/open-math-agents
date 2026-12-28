import Dec27IDGridPower

/-! The same two coordinates work in every translated one-dimensional box. -/
namespace ThreeCubesResearch.CubeFactor.Grid.Pair

variable {n : ℤ} {p : ℕ}

def modulus (d : ℤ) (p k : ℕ) : ℤ := d^3*(p:ℤ)^k

structure Mark (n C x y d r : ℤ) (p k : ℕ) : Prop where
  source : Row n x y d r p
  positive : 0<k
  density : d^652 ≤ modulus d p k ^ 207 ∧ modulus d p k ^ 207 ≤ (p:ℤ)^207*d^652
  first : |x|^326 ≤ C * modulus d p k ^119
  second : |y|^326 ≤ C * modulus d p k ^119
  translated : ∀ u : ℤ, ∃ z t : ℤ, d∣z ∧
    n=x^3+y^3+z^3+modulus d p k*t ∧ (t:ZMod p)≠0 ∧
    |z-u|^326 ≤ C * modulus d p k ^119

theorem fixed_prime (hn : n≠0) (hp : p.Prime) (hi : p%3=2)
    (hp₀ : 126<p) (hpn : n.natAbs<p) (H : ℕ) :
    ∃ x y d r k, (H:ℤ)<d ∧ Mark n (constant n^326*(p:ℤ)^207) x y d r p k := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,d,r,hd,h⟩ := rows hn hp hp₀ H
  have hr : (r:ZMod p)≠0 := by rw [h.residue];exact small_nonzero hn hpn
  have hd0 := h.positive
  have hp1 : 1<(p:ℤ) := by omega
  obtain ⟨k,hk,hlo,hhi⟩ := balance hp1 hd0
  let P := (p:ℤ)^k
  have hP : 0<P := pow_pos (by omega : 0<(p:ℤ)) _
  have hB := constant_one hn
  have hw := width hd0 hP hhi
  have hb : ∀ a : ℤ, |a| ≤ constant n*(d*P) →
      |a|^326 ≤ constant n^326*(p:ℤ)^207 * modulus d p k ^119 := by
    intro a ha
    calc
      _ ≤ (constant n*(d*P))^326 := pow_le_pow_left₀ (abs_nonneg _) ha _
      _ = constant n^326 * (d*P)^326 := mul_pow ..
      _ ≤ constant n^326 * ((p:ℤ)^207 * (d^3*P)^119) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := (mul_assoc ..).symm
  refine ⟨x,y,d,r,k,hd,h,hk,density hd0 hlo hhi,
    hb x (fixed_width hn hd0 hP hlo h.first),hb y (fixed_width hn hd0 hP hlo h.second),?_⟩
  intro u
  obtain ⟨a,t,ha,ht,hu⟩ := CubicReturn.Greedy.lift hi
    (a:=1) (by simp) hr hk hd0 u
  rw [one_mul] at ha
  have hs : d*P ≤ constant n*(d*P) := le_mul_of_one_le_left (by positivity) hB
  refine ⟨d*a,t,dvd_mul_right ..,?_,ht,hb _ (hu.trans hs)⟩
  rw [h.identity,ha]
  unfold modulus
  ring

theorem short (hn : n≠0) :
    ∃ C : ℤ, 0<C ∧ ∀ H : ℕ, ∃ M x y : ℤ, (H:ℤ)<M ∧
      |x|^326≤C*M^119 ∧ |y|^326≤C*M^119 ∧
      ∀ u : ℤ, ∃ z : ℤ, M∣n-x^3-y^3-z^3 ∧ |z-u|^326≤C*M^119 := by
  obtain ⟨p,hp,hi,_,h₀,hpn⟩ := prime n 0
  have hb := constant_one hn
  have hp1 : 1 ≤ (p:ℤ) := by omega
  refine ⟨constant n^326*(p:ℤ)^207,by positivity,?_⟩
  intro H
  obtain ⟨x,y,d,r,k,hd,hm⟩ := fixed_prime hn hp hi h₀ hpn H
  refine ⟨modulus d p k,x,y,?_,hm.first,hm.second,?_⟩
  · have hd₀ := hm.source.positive
    apply hd.trans_le
    unfold modulus
    exact (le_self_pow₀ (by omega : 1≤d) (by decide : 3≠0)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp1))
  intro u
  obtain ⟨z,t,_,h,_,hz⟩ := hm.translated u
  exact ⟨z,⟨t,by linear_combination h⟩,hz⟩

#print axioms fixed_prime
#print axioms short

end ThreeCubesResearch.CubeFactor.Grid.Pair
