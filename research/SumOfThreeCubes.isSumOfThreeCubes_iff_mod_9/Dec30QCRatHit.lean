import Dec30QCIncHit
import Dec30QCRatScale

/-! Every rational input at a hard integral output admits these cleared integer equations. -/
namespace ThreeCubesResearch.QC

namespace Center

set_option maxHeartbeats 790000

variable {n x y u p b c d : ℤ} {g z h : ℚ}

private theorem clear_scaled (hn : Hard n) (hi : Hit n x y u g z h)
    (r q : ℤ) (hp : (r:ℚ)*g=p) (hq : (r:ℚ)*z=q) :
    ∃ a : ℤ, (r:ℚ)^2*h=a ∧
      Inc (n*r^3) p q a (r*(x+y)) (r*y) (r*u) ∧
      W (n*r^3) p a*(r*(x+y))=3*p*(n*r^3)*(n*r^3+q^3) := by
  have ho : n=(x+y)*((x+y)^2-3*(x+y)*y+3*y^2)+u^3 := by
    linear_combination -hi.output
  have hs := pair_nonzero hn ho
  let A := (r:ℚ)^2*h
  have he₀ := hi.level
  have hw₀ := hi.weight
  have ht₀ := hi.third
  have hd₀ := hi.difference
  unfold GURotateSecant.V at he₀
  unfold GURotateSecant.W at hw₀
  unfold GURotateSecant.B at ht₀
  unfold GURotateSecant.Q GURotateSecant.P at hd₀
  have hy₀ : 3*z^3*y=g*(3*g^2+4*h)*(x+y)-3*g*n+h*(2*g^2+3*h) := by
    linear_combination (3*((x:ℚ)+y)*he₀-hd₀)/2
  have he : (q:ℚ)^3=↑(n*r^3)+p*(2*(p:ℚ)^2+3*A) := by
    rw [← hq,← hp]
    push_cast
    unfold A
    linear_combination (r:ℚ)^3*he₀
  have hy : 3*(q:ℚ)^3*↑(r*y)=p*(3*(p:ℚ)^2+4*A)*↑(r*(x+y))-
      3*(p:ℚ)*↑(n*r^3)+A*(2*(p:ℚ)^2+3*A) := by
    rw [← hq,← hp]
    push_cast
    unfold A
    linear_combination (r:ℚ)^4*hy₀
  have ht : (q:ℚ)^2*u=↑(n*r^2)-((p:ℚ)^2+A)*↑(x+y) := by
    rw [← hq,← hp]
    push_cast
    unfold A
    linear_combination (r:ℚ)^2*ht₀
  have ha : ∃ a : ℤ, A=a := by
    obtain ⟨a,ha⟩ := three_shift he hy
    obtain ⟨i,j,hij⟩ := Int.prime_three.coprime_iff_not_dvd.mpr hs
    have hij' : (i:ℚ)*3+j*↑(x+y)=1 := by exact_mod_cast hij
    refine ⟨i*a+j*(n*r^2-q^2*u-p^2*(x+y)),?_⟩
    push_cast at ht hij' ⊢
    linear_combination (i:ℚ)*ha+(j:ℚ)*ht-A*hij'
  obtain ⟨a,ha⟩ := ha
  rw [ha] at he hy ht
  have ht' : q^2*u=n*r^2-(p^2+a)*(x+y) := by exact_mod_cast ht
  refine ⟨a,ha,⟨by exact_mod_cast he,?_,by exact_mod_cast hy,?_⟩,?_⟩
  · linear_combination r*ht'
  · linear_combination r^3*ho
  · apply Int.cast_injective (α:=ℚ)
    unfold W
    push_cast
    rw [← hq,← hp,← ha]
    unfold A
    linear_combination (r:ℚ)^7*hw₀

theorem scale_of_hit (hn : Hard n) (hz : z ≠ 0) (hi : Hit n x y u g z h) :
    ∃ p b c d a : ℤ, Scale n p b c d a (x+y) y u ∧
      (c:ℚ)*z=b ∧ ↑(d*c)*g=p ∧ (↑(d*c):ℚ)^2*h=a := by
  let c : ℤ := z.den
  let b := z.num
  let w := (c:ℚ)*g
  let d : ℤ := w.den
  let p := w.num
  have hc : 0 < c := by unfold c;exact_mod_cast z.den_pos
  have hd : 0 < d := by unfold d;exact_mod_cast w.den_pos
  have he : (c:ℚ)*z=b := by
    have e : (b:ℚ)/(c:ℚ)=z := by unfold b c;push_cast;exact Rat.num_div_den z
    rw [mul_comm]
    exact ((div_eq_iff (by positivity : (c:ℚ) ≠ 0)).mp e).symm
  have hb : b ≠ 0 := by
    intro e
    rw [e,Int.cast_zero] at he
    exact mul_ne_zero (by positivity : (c:ℚ) ≠ 0) hz he
  have hp : (↑(d*c):ℚ)*g=p := by
    have e : (p:ℚ)/(d:ℚ)=w := by unfold p d;push_cast;exact Rat.num_div_den w
    rw [Int.cast_mul,mul_assoc,mul_comm (d:ℚ)]
    exact ((div_eq_iff (by positivity : (d:ℚ) ≠ 0)).mp e).symm
  have hq : (↑(d*c):ℚ)*z=↑(d*b) := by rw [Int.cast_mul,mul_assoc,he,Int.cast_mul]
  obtain ⟨a,ha,hrow,hw⟩ := clear_scaled hn hi (d*c) (d*b) hp hq
  exact ⟨p,b,c,d,a,⟨hb,hc,hd,z.isCoprime_num_den,w.isCoprime_num_den,
    by linear_combination -hi.output,hrow,hw⟩,he,hp,ha⟩

#print axioms scale_of_hit

end Center

end ThreeCubesResearch.QC
