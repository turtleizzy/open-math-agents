import Dec28GRMoving

/-!
Two eliminations for moving scalars. The first counts small remainders.
The second recovers the large coordinate from a divisor or a fixed cubic.
-/

namespace ThreeCubesResearch.GRMoving

variable {p q n Y a d e m f g k α β γ z w u v W L : ℤ}

def value (w m Y : ℤ) := w^3*((12*w*Y^3)^3-m^3)
def weight (f k γ : ℤ) := f*k^2*γ

theorem eliminate (h₁ : a∣(w^3-z^3)*m) (h₂ : a∣12*w^2*Y^3-z*m) :
    a∣value w m Y := by
  have h₃ := Int.modEq_iff_dvd.mpr h₂
  have h₄ := Int.modEq_iff_dvd.mp (h₃.pow 3)
  rw [show value w m Y=((12*w^2*Y^3)^3-(z*m)^3)-((w^3-z^3)*m)*m^2 by
    unfold value;ring]
  exact dvd_sub h₄ (dvd_mul_of_dvd_left h₁ _)

theorem System.divisors (r : System p q a Y d e n m) :
    a∣value (3*q) m Y ∧ a∣value p m Y := by
  have h : a∣((3*q)^3-p^3)*m :=
    ⟨81*b p q d e*c p q d e,by have h := r.product;unfold diff at h;linear_combination h⟩
  constructor
  · apply eliminate h
    refine ⟨27*q^2*a^2+81*e^2,?_⟩
    have t := r.second
    unfold rem at t
    linear_combination t
  · apply eliminate (z:=3*q)
    · rw [show (p^3-(3*q)^3)*m= -(((3*q)^3-p^3)*m) by ring]
      exact dvd_neg.mpr h
    · refine ⟨3*p^2*a^2+9*d^2,?_⟩
      have t := r.first
      unfold rem at t
      linear_combination 3*t

theorem shifted (h : a∣value w m Y) (t : d=v*Y-u*a) :
    a∣w^3*((12*w*d^3)^3-(m*v^3)^3) := by
  have ht : d ≡ v*Y [ZMOD a] := Int.modEq_iff_dvd.mpr ⟨u,by linear_combination -t⟩
  have h₁ := Int.modEq_iff_dvd.mp (((Int.ModEq.refl (12*w)).mul (ht.pow 3)).pow 3)
  rw [show w^3*((12*w*d^3)^3-(m*v^3)^3)=
      value w m Y*v^9-w^3*((12*w*(v*Y)^3)^3-(12*w*d^3)^3) by unfold value;ring]
  exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right h₁ _)

theorem Assignment.relation (t : Assignment p q a d e m f g k α β γ) :
    weight f k γ∣γ*((3*q)^3-p^3)^2 ∧
    p∣weight f k γ+β*(3*q)^3 ∧ q∣weight f k γ+β*p^3 := by
  have h := t.diff_eq
  have i := t.minus
  have j := t.add
  unfold diff at h
  unfold b at i
  unfold c at j
  unfold weight
  refine ⟨⟨f*g^2,?_⟩,⟨β*p^2+2*f*k*e,?_⟩,⟨27*β*q^2+2*f*k*d,?_⟩⟩
  · rw [h]
    ring
  · linear_combination β*h-f*k*(i+j)
  · linear_combination -β*h+f*k*(i-j)

theorem System.link (r : System p q a Y d e n m)
    (t : Assignment p q a d e m f g k α β γ) :
    108*p^2*q^2*weight f k γ*β*rem a Y =
      m*(β^2*((3*q)^3-p^3)^2+2*β*weight f k γ*((3*q)^3+p^3)+(weight f k γ)^2) := by
  have e := r.formula t
  rw [show 108*p^2*q^2*weight f k γ*β*rem a Y=
    weight f k γ*β*(108*p^2*q^2*rem a Y) by ring,e,t.cofactor,show (3*q)^3-p^3=f*g*k from t.diff_eq]
  unfold weight plus
  ring

theorem divisor_or_cubic (h : W∣γ*(z^3-w^3)^2)
    (he : L*z=3*(W+β*w^3)) :
    W∣γ*w^6*(27*β^3*w^6-L^3)^2 := by
  have h₁ : W∣(L*z)^3-(3*β*w^3)^3 := by
    have ht : 3*β*w^3 ≡ L*z [ZMOD W] :=
      Int.modEq_iff_dvd.mpr ⟨3,by linear_combination he⟩
    exact Int.modEq_iff_dvd.mp (ht.pow 3)
  let A := L^3*(z^3-w^3)
  let B := (L*z)^3-(3*β*w^3)^3
  have h₂ : W∣γ*A^2 := by
    rw [show γ*A^2=γ*(z^3-w^3)^2*L^6 by unfold A;ring]
    exact dvd_mul_of_dvd_left h _
  rw [show γ*w^6*(27*β^3*w^6-L^3)^2=γ*A^2+B*(γ*(B-2*A)) by unfold A B;ring]
  exact dvd_add h₂ (dvd_mul_of_dvd_left h₁ _)

theorem special {R : ℤ} (hz : z≠0) (hW : W≠0)
    (he : L*z=3*(W+β*w^3)) (hc : L=3*β*w^2)
    (h : 12*z^2*w^2*W*β*R=m*(β^2*(z^3-w^3)^2+2*β*W*(z^3+w^3)+W^2)) :
    W=β*w^2*(z-w) ∧ 12*w^4*R=m*(z^3+z^2*w+3*z*w^2-w^3) := by
  have hf : W=β*w^2*(z-w) := by
    rw [hc] at he
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination -he
  refine ⟨hf,?_⟩
  rw [hf] at h hW
  have hb := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hW).1).1
  have ha := (mul_ne_zero_iff.mp hW).2
  apply mul_left_cancel₀ (show z^2*β^2*(z-w)≠0 by positivity)
  linear_combination h

theorem translated (z w : ℤ) :
    z^3+z^2*w+3*z*w^2-w^3=(z-w)^3+4*w*(z-w)^2+8*w^2*(z-w)+4*w^3 := by
  ring

#print axioms System.divisors
#print axioms shifted
#print axioms Assignment.relation
#print axioms System.link
#print axioms divisor_or_cubic
#print axioms special
#print axioms translated

end ThreeCubesResearch.GRMoving
