import Dec28XSTriUniform
import Dec28XSTriRootDiff

/-! At n congruent to -6 modulo 27 only the exchange of one particular
pair can occur in a sufficiently accurate row. -/
namespace ThreeCubesResearch.XS.Tri.Six

theorem cube_trunc {x : ℤ} (h : 3∣x-1) : 27∣x^3-3*x+2 := by
  obtain ⟨a,g⟩ := h
  exact ⟨a^3+a^2,by rw [show x=3*a+1 by omega]; ring⟩

theorem mod_three (x : ℤ) : 3∣x^3-x := by
  rcases (by omega : 3∣x ∨ 3∣x-1 ∨ 3∣x+1) with ⟨q,rfl⟩|⟨q,e⟩|⟨q,e⟩
  · exact ⟨9*q^3-q,by ring⟩
  · exact ⟨9*q^3+9*q^2+2*q,by rw [show x=3*q+1 by omega]; ring⟩
  · exact ⟨9*q^3-9*q^2+2*q,by rw [show x=3*q-1 by omega]; ring⟩

theorem shape {x y z n : ℤ} (hn : 27∣n+6) (eq : 27∣x^3+y^3+z^3-n) :
    3∣x-1 ∧ 3∣y-1 ∧ 3∣z-1 ∧ 9∣x+y+z ∧ (9∣x-y ∨ 9∣y-z ∨ 9∣z-x) := by
  obtain ⟨a,p,q,u⟩ := cubic_residue x
  obtain ⟨b,s,t,v⟩ := cubic_residue y
  obtain ⟨c,e,f,w⟩ := cubic_residue z
  have hx : 3∣x-1 := by have := mod_three x; omega
  have hy : 3∣y-1 := by have := mod_three y; omega
  have hz : 3∣z-1 := by have := mod_three z; omega
  have sum : 9∣x+y+z := by
    have := cube_trunc hx
    have := cube_trunc hy
    have := cube_trunc hz
    omega
  refine ⟨hx,hy,hz,sum,?_⟩
  clear * - hx hy hz sum
  have u : (9:ℤ)∣3*x-3 := by obtain ⟨k,h⟩ := hx; exact ⟨k,by omega⟩
  rcases (by omega : 9∣x-y ∨ 9∣x-y-3 ∨ 9∣x-y+3) with h|h|h
  · exact Or.inl h
  · right; right; omega
  · right; left; omega

theorem step_factor {U V W n a b c : ℤ} {r j : ℕ} (hr : r≤j) (pj : 0<j)
    (h : (3:ℤ)^(j+(r+1))∣U^3+V^3+W^3-n)
    (k : (3:ℤ)^(j+1+(r+1))∣(U+3^j*a)^3+(V+3^j*b)^3+(W+3^j*c)^3-n) :
    (3:ℤ)^r∣a*U^2+b*V^2+c*W^2 := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  obtain ⟨u,hu⟩ : (3:ℤ)∣3^j := dvd_pow_self _ pj.ne'
  have main : a*U^2+b*V^2+c*W^2 =
      3^r*(3*t-s) - 3^j*((a^2*U+b^2*V+c^2*W)+u*(a^3+b^3+c^3)) := by
    apply mul_left_cancel₀ (pow_ne_zero (j+1) (by decide : (3:ℤ)≠0))
    rw [pow_add,pow_succ] at hs
    rw [pow_add,pow_succ _ j,pow_succ _ r] at ht
    rw [pow_succ]
    linear_combination ht - hs -
      (3:ℤ)^j*3^j*(a^3+b^3+c^3)*hu
  rw [main]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ hr) _)

theorem only_pair {U V W a b c : ℤ}
    (ha : |a|≤1) (hb : |b|≤1) (hc : |c|≤1) (unit : 3∣U-1)
    (eq : 9∣U-V) (sum : 9∣U+V+W)
    (tan : 9∣a*U^2+b*V^2+c*W^2) : a+b=0 ∧ c=0 := by
  have h : (3:ℤ)^2∣a+b+4*c := by
    apply cancel_pow (unit_pow (by omega : ¬3∣U) 2)
    have y : V ≡ U [ZMOD 9] := Int.modEq_iff_dvd.mpr eq
    have z : W ≡ -2*U [ZMOD 9] := Int.modEq_iff_dvd.mpr (by omega)
    have d := ((((y.pow 2).mul_left b).add ((z.pow 2).mul_left c)).add_left (a*U^2)).dvd
    convert! dvd_add d tan using 1
    ring
  norm_num at h
  rw [abs_le] at ha hb hc
  obtain ⟨q,e⟩ := h
  have : q=0 := by omega
  omega

#print axioms shape
#print axioms step_factor
#print axioms only_pair
end ThreeCubesResearch.XS.Tri.Six
