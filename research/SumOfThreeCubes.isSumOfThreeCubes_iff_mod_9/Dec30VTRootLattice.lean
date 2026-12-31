import Mathlib

/-! A short vector giving a generator of an ideal in the real quadratic order. -/
namespace ThreeCubesResearch.VT.RootThree

set_option maxHeartbeats 2200000

variable {q u v t : ℤ}

theorem short {L : ℤ} (h : 0<L) {K : ℕ} (p : 0<K) (t : ℤ) :
    ∃ a : ℤ, ∃ d : ℕ, 0<d ∧ d≤K ∧ ((K:ℤ)+1)*|d*t-a*L|≤L := by
  obtain ⟨y,g,s⟩ := Real.exists_rat_abs_sub_le_and_den_le ((t:ℝ)/L) p
  refine ⟨y.num,y.den,y.pos,s,?_⟩
  have i : (0:ℝ)<y.den := by exact_mod_cast y.pos
  have l : (0:ℝ)<L := by exact_mod_cast h
  rw [Rat.cast_def,div_sub_div _ _ l.ne' i.ne',abs_div,
    abs_of_pos (by positivity : (0:ℝ)<L*y.den),
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_comm (L:ℝ) (y.num:ℝ)] at g
  have e : ((K:ℝ)+1)*|(y.den:ℝ)*t-y.num*L|≤L := by
    rw [mul_comm (y.den:ℝ)]
    apply le_of_mul_le_mul_right _ i
    linarith
  exact_mod_cast e

theorem no_sqrt {d : ℕ} (p : 0<d) (a : ℤ) : a^2≠3*(d:ℤ)^2 := by
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    intro e
    obtain ⟨u,rfl⟩ := Int.prime_three.dvd_of_dvd_pow (show 3∣a^2 from ⟨_,e⟩)
    have g : 3∣(d:ℤ)^2 := ⟨u^2,by linarith⟩
    have k : 3∣d := by exact_mod_cast Int.prime_three.dvd_of_dvd_pow g
    obtain ⟨v,rfl⟩ := k
    apply ih v (by omega) (by omega) u
    push_cast at e
    linarith

theorem vector {L : ℤ} (p : 2≤L) (t : ℤ) :
    ∃ u v : ℤ, L∣u-t*v ∧ u^2<2*L ∧ 3*v^2<2*L ∧ u^2≠3*v^2 := by
  let M := L.toNat/2
  let K := M.sqrt
  have kp : 0<K := Nat.sqrt_pos.mpr (by unfold M;omega)
  have a : 2*K^2≤L.toNat := by have := Nat.sqrt_le' M;unfold K;omega
  have b : L.toNat<2*(K+1)^2 := by
    have : M<(K+1)*(K+1) := Nat.sqrt_lt.mp (by unfold K;omega)
    rw [sq]
    unfold M at *
    omega
  obtain ⟨x,d,o,g,e⟩ := short (by omega : 0<L) kp t
  let u : ℤ := d*t-x*L
  refine ⟨u,d,⟨-x,by unfold u;ring⟩,?_,?_,no_sqrt o _⟩
  · have w : L<2*((K:ℤ)+1)^2 := by
      have c : (↑L.toNat:ℤ)<2*((K:ℤ)+1)^2 := by exact_mod_cast b
      omega
    have r := mul_self_le_mul_self (by positivity) e
    change ((K:ℤ)+1)*|u| * (((K:ℤ)+1)*|u|)≤L*L at r
    rw [mul_mul_mul_comm,abs_mul_abs_self] at r
    apply lt_of_mul_lt_mul_left _ (show 0≤((K:ℤ)+1)^2 by positivity)
    nlinarith [mul_lt_mul_of_pos_right w (by omega : 0<L)]
  have c := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left g 2)).trans a
  have y : 2*(d:ℤ)^2≤(↑L.toNat:ℤ) := by exact_mod_cast c
  omega

theorem generator (p : q≤ -2) (r : q%3=1) (k : q∣t^2-3) :
    ∃ u v : ℤ, q∣u-t*v ∧ u^2-3*v^2=q := by
  obtain ⟨u,v,l,i,j,g⟩ := vector (by omega : 2≤ -q) t
  rw [neg_dvd] at l
  have o : q ∣ u^2-3*v^2 := by
    rw [show u^2-3*v^2=(u-t*v)*(u+t*v)+(t^2-3)*v^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left l _) (dvd_mul_of_dvd_left k _)
  obtain ⟨z,e⟩ := o
  have lo : -2<z := by
    by_contra! x
    nlinarith [sq_nonneg v,mul_le_mul_of_nonpos_left x (by omega : q≤0)]
  have hi : z<2 := by
    by_contra! x
    nlinarith [sq_nonneg u,mul_le_mul_of_nonpos_left x (by omega : q≤0)]
  have sq : u^2%3≠2 := by
    rcases show u=3*(u/3) ∨ u=3*(u/3)+1 ∨ u=3*(u/3)+2 by omega with h|h|h <;>
      rw [h] <;> ring_nf <;> omega
  exact ⟨u,v,l,by interval_cases z <;> omega⟩

#print axioms vector
#print axioms generator

end ThreeCubesResearch.VT.RootThree
