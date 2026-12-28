import Dec27IDOppositeCube
import Dec27IDOppositeLink

/-! Passage from rational parameters to the integral height calculation. -/
namespace ThreeCubesResearch.ID.Opposite
open _root_.ThreeCubesResearch.ID.Opposite.Height

variable {n x y z : ℤ} {m s d c : ℚ}

private theorem ratio {t : ℚ} {S : ℤ} (hs : S≠0) (ht : t≠0) :
    ∃ a b : ℤ, 0<a ∧ b≠0 ∧ IsCoprime a b ∧ (a:ℚ)*t=b*S ∧ a∣(t.den:ℤ)*S := by
  let r := t/S
  let a : ℤ := r.den
  let b := r.num
  have ha : 0<a := by unfold a;exact_mod_cast r.den_pos
  have hc : IsCoprime a b := r.isCoprime_num_den.symm
  have ha' : (a:ℚ)≠0 := by exact_mod_cast ha.ne'
  have hs' : (S:ℚ)≠0 := by exact_mod_cast hs
  have he : (b:ℚ)/a=t/S := by unfold b a;push_cast;exact r.num_div_den
  have hi : (a:ℚ)*t=b*S := by
    field_simp at he
    linear_combination -he
  have hb : b≠0 := by
    intro h
    rw [h,Int.cast_zero,zero_mul] at hi
    exact mul_ne_zero ha' ht hi
  refine ⟨a,b,ha,hb,hc,hi,?_⟩
  have hg : (t.den:ℚ)≠0 := by exact_mod_cast t.den_ne_zero
  apply hc.dvd_of_dvd_mul_left
  refine ⟨t.num,?_⟩
  have h : (b:ℚ)*(t.den*S)=(a:ℚ)*t.num := by
    have et := (div_eq_iff hg).mp t.num_div_den
    linear_combination -(t.den:ℚ)*hi-(a:ℚ)*et
  exact_mod_cast h

theorem Data.link (b : Data n x y z m s d c) (hs : s≠0) (hm : m+2≠0) :
    ∃ S E C a r : ℤ, Link (n*(d.den:ℤ)^3) S E C a r ∧
      s*d.den=S ∧ c*d.den=C ∧ (a:ℚ)*(m+2)=r*S ∧
      a∣12*((m+2).den:ℤ)*(n*(d.den:ℤ)^3) := by
  let H : ℤ := d.den
  let N := n*H^3
  obtain ⟨i,hi⟩ := b.sum_int
  obtain ⟨j,hj⟩ := b.third_int
  let S := i*H
  let C := j*H
  let E := d.num
  have hh : (H:ℚ)≠0 := by unfold H;exact_mod_cast d.den_ne_zero
  have hS : s*H=S := by rw [hi];simp [S]
  have hC : c*H=C := by rw [hj];simp [C]
  have hE : d*H=E := by
    have h : (E:ℚ)/H=d := by unfold E H;push_cast;exact d.num_div_den
    exact ((div_eq_iff hh).mp h).symm
  have hN : (n:ℚ)*H^3=N := by simp [N]
  have hS' : (S:ℚ)≠0 := by rw [←hS];exact mul_ne_zero hs hh
  have hS0 : S≠0 := by exact_mod_cast hS'
  obtain ⟨a,r,ha,hr,hc,he,hg⟩ := ratio hS0 hm
  have hin : 4*(N:ℚ)=(S:ℚ)^3-S*(E:ℚ)^2+4*(C:ℚ)^3 := by
    rw [←hN,←hS,←hE,←hC]
    linear_combination (H:ℚ)^3*b.source
  have hsh : 4*(r:ℚ)*((S:ℚ)^3-N-2*(C:ℚ)^3)=a*(9*(S:ℚ)^2-(E:ℚ)^2) := by
    apply mul_left_cancel₀ hS'
    have hj' : 4*(m+2)*((S:ℚ)^3-N-2*(C:ℚ)^3)=
        S*(9*(S:ℚ)^2-(E:ℚ)^2) := by
      rw [←hN,←hS,←hE,←hC]
      linear_combination (H:ℚ)^3*shifted b.source b.line
    linear_combination (a:ℚ)*hj'-4*((S:ℚ)^3-N-2*(C:ℚ)^3)*he
  have hl : Link N S E C a r := ⟨ha,hr,hS0,hc,by exact_mod_cast hin,by exact_mod_cast hsh⟩
  exact ⟨S,E,C,a,r,hl,by simpa only [H,Int.cast_natCast] using hS,
    by simpa only [H,Int.cast_natCast] using hC,he,hl.divisor hg⟩

#print axioms Data.link

end ThreeCubesResearch.ID.Opposite
