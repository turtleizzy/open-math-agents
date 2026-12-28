import Dec27IDGridLift

/-! A quartic change of two coordinates applied to the scaled Newton family. -/
namespace ThreeCubesResearch.CubeFactor.Grid.Pair

variable {n d D T R : ℤ} {p : ℕ}

def target (n : ℤ) := 126^2*n

theorem quartic (h : n*d=n-243*T^3) :
    n=(T*(3+5*d))^3+(T*(6+d))^3+d^3*(n-126*T^3) := by
  linear_combination -(d^2+d+1)*h

theorem scaled (hn : n≠0) : target n ≠ 0 := by unfold target; positivity

theorem admissible (n : ℤ) : ¬(target n ≡ 4 [ZMOD 9] ∨ target n ≡ 5 [ZMOD 9]) := by
  unfold target Int.ModEq
  omega

structure Input (n T D R : ℤ) (p : ℕ) : Prop where
  identity : n=126*T^3+D^3*R
  opposite : n*T<0
  multiple : 42*n ∣ T
  positive : 0<D
  cop : IsCoprime D (42*n)
  size : |T|^57 ≤ bound (target n) * D^119
  inner : (D:ZMod p)=1
  center : (T:ZMod p)=0
  residue : (R:ZMod p)=(n:ZMod p)

theorem input (hn : n≠0) (hp : p.Prime) (hp₀ : 126<p) (H : ℕ) :
    ∃ T D R : ℤ, (H:ℤ)<D ∧ Input n T D R p := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,D,r,hD,hL,hf,hr,c,hc⟩ :=
    select_divisor (scaled hn) (admissible n) hp hp₀ H
  let T := 42*n*c
  have hx : x=126*T := by
    unfold target at hc
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    unfold T
    linear_combination hc
  have hcop : IsCoprime D (126^2) := hL.cop.of_isCoprime_of_dvd_right
    ⟨42*n,by unfold target; ring⟩
  have hcop' : IsCoprime D (42*n) := hL.cop.of_isCoprime_of_dvd_right
    ⟨126^2,by unfold target;ring⟩
  have he := hL.identity
  rw [hx] at he
  unfold target at he
  have hs : (126:ℤ)^2 ∣ r := by
    apply (show IsCoprime (126^2) (D^3) from hcop.symm.pow_right).dvd_of_dvd_mul_left
    exact ⟨n-126*T^3,by linear_combination -he⟩
  obtain ⟨R,hR⟩ := hs
  have h126 : (126:ZMod p) ≠ 0 := by
    simpa using small_nonzero (p:=p) (a:=126) (by decide) (by simpa using hp₀)
  have hr' : (R:ZMod p)=(n:ZMod p) := by
    unfold target at hr
    rw [hR] at hr
    push_cast at hr
    apply mul_left_cancel₀ (pow_ne_zero 2 h126)
    rw [show (126:ZMod p)^2=15876 by norm_num]
    exact hr
  have id : n=126*T^3+D^3*R := by
    rw [hR] at he
    apply mul_left_cancel₀ (by decide : (126:ℤ)^2≠0)
    linear_combination he
  refine ⟨T,D,R,hD,id,?_,⟨c,rfl⟩,by omega,hcop',?_,hf,?_,hr'⟩
  · have ho := hL.opposite
    rw [hx] at ho
    unfold target at ho
    nlinarith
  · apply le_trans _ hL.size
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [hx,abs_mul 126 T]
    exact le_mul_of_one_le_left (abs_nonneg T) (by norm_num : 1≤|(126:ℤ)|)
  · have eq := congrArg (fun z : ℤ => (z:ZMod p)) id
    simp [hf,hr',h126] at eq
    exact eq

#print axioms quartic
#print axioms input

end ThreeCubesResearch.CubeFactor.Grid.Pair
