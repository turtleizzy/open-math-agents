import EqualSumTransfer
import RationalPolynomialGluing

/-! Interpolation of equal-sum and equal-cube-sum pairs at good and bad
primes of the denominator. -/
namespace ThreeCubesResearch.EqualSumApproximation
open EqualSumTransfer Polynomial

/-- The chart contains the cyclic permutation of every generic rational triple. -/
theorem cyclic {d x y z : ℚ} (hd : d≠0) (hp : x+y≠0) (hm : x-y≠0) :
    ∃ b u v k : ℚ, chart d b u v k = ![x,y,z,d*z,d*x,d*y] := by
  let i := (y+z)/2
  let j := (x+z)/2
  let l := (x+y)/2
  have hl : l≠0 := div_ne_zero hp (by norm_num)
  have hdiff : i-j≠0 := by dsimp [i,j]; intro h; apply hm; linarith
  let b := d*l
  let u := (i-j)/b
  let v := -j/(d*(i-j))
  let k := 1/d
  have hb : b≠0 := mul_ne_zero hd hl
  have ha : b*first d u v=i := by dsimp [first,u,v]; field_simp; ring
  have hj : b*second d u v k=j := by
    have e : second d u v k= -d*u*v := by dsimp [second,correction,k]; field_simp; ring
    rw [e]; dsimp [u,v]; field_simp
  have hc : b*short d u v k=j := by dsimp [short,k,u,v]; field_simp
  have hk : b*k=l := by dsimp [b,k]; field_simp
  let T := first d u v + second d u v k+k
  have ht : b*T=x+y+z := by dsimp [T]; dsimp [i,j,l] at ha hj hk; linear_combination ha+hj+hk
  refine ⟨b,u,v,k,?_⟩
  funext idx
  fin_cases idx
  · change b*(T-2*first d u v)=x
    linear_combination ht-2*ha
  · change b*(T-2*second d u v k)=y
    linear_combination ht-2*hj
  · change b*(T-2*k)=z
    linear_combination ht-2*hk
  · change b*(d*T-2)=d*z
    dsimp [b,l] at *; linear_combination d*ht
  · change b*(2+2*d*short d u v k-d*T)=d*x
    dsimp [b,i,j,l] at *; linear_combination 2*d*hc-d*ht
  · change b*(d*(T-2*short d u v k))=d*y
    linear_combination d*ht-2*d*hc

private noncomputable def line (a b : ℚ) : ℚ[X] := C a+(C b-C a)*X

private theorem eval_line (a b : ℚ) : (line a b).eval 0=a ∧ (line a b).eval 1=b := by
  simp [line]

/-- An arbitrary prescribed triple is attained modulo any good modulus A
and any positive power of the odd denominator d, all at once. -/
theorem mixed {d A : ℕ} (hd : d≠0) (hA : A≠0) (cop : A.Coprime d)
    (odd : IsCoprime (d:ℤ) 2) (a : ℕ) (x y z : ℤ) (hp : x+y≠0) (hm : x-y≠0) :
    HasLift d ((A:ℤ)*d^(a+1)) x y z := by
  obtain ⟨b,u,v,k,he⟩ := cyclic (d:=(d:ℚ)) (x:=(x:ℚ)) (y:=(y:ℚ)) (z:=(z:ℚ))
    (by exact_mod_cast hd) (by exact_mod_cast hp) (by exact_mod_cast hm)
  obtain ⟨U,V,K,ex,ey,ez,pc⟩ := odd_parameters (d:ℤ) odd (a+1) x y z
  let f := chart (C (d:ℚ)) (line b 1) (line u U) (line v V) (line k K)
  let s : Fin 6 → ℤ := ![x,y,z,(d:ℤ)*z,(d:ℤ)*x,(d:ℤ)*y]
  let e := chart (d:ℤ) 1 U V K
  have hf (t : ℚ) (i : Fin 6) : (f i).eval t=
      chart (d:ℚ) ((line b 1).eval t) ((line u U).eval t)
        ((line v V).eval t) ((line k K).eval t) i := by
    simpa [f] using chart_map (evalRingHom t) (C (d:ℚ)) (line b 1) (line u U) (line v V) (line k K) i
  have h₀ (i : Fin 6) : (f i).eval 0=(s i:ℚ) := by
    rw [hf,(eval_line ..).1,(eval_line ..).1,(eval_line ..).1,(eval_line ..).1,he]
    fin_cases i <;> simp [s]
  have h₁ (i : Fin 6) : (f i).eval 1=(e i:ℚ) := by
    rw [hf,(eval_line ..).2,(eval_line ..).2,(eval_line ..).2,(eval_line ..).2]
    symm
    simpa [e] using chart_map (Int.castRingHom ℚ) (d:ℤ) 1 U V K i
  obtain ⟨t,w,hw⟩ := RationalPolynomialGluing.patch f A (d^(a+1)) hA (pow_ne_zero _ hd)
    (cop.pow_right _) s e h₀ h₁
  have p (i : Fin 6) := (hw i).1
  have eqs := chart_equations (d:ℚ) ((line b 1).eval (t:ℚ)) ((line u U).eval (t:ℚ))
    ((line v V).eval (t:ℚ)) ((line k K).eval (t:ℚ))
  dsimp only at eqs
  simp only [← hf (t:ℚ), p] at eqs
  have join {i : Fin 6} {j : ℤ} (h : e i≡j [ZMOD (d:ℤ)^(a+1)]) (hs : s i=j) :
      w i≡j [ZMOD (A:ℤ)*d^(a+1)] := by
    apply Int.modEq_and_modEq_iff_modEq_mul (by simpa using cop.pow_right (a+1)) |>.mp
    exact ⟨hs ▸ (hw i).2.1,(by exact_mod_cast (hw i).2.2 : w i≡e i [ZMOD (d:ℤ)^(a+1)]).trans h⟩
  have dc : w 3≡e 3 [ZMOD (d:ℤ)] := by
    have h : w 3≡e 3 [ZMOD (d:ℤ)^(a+1)] := by exact_mod_cast (hw 3).2.2
    rw [pow_succ'] at h
    exact h.of_mul_right _
  obtain ⟨r,l,bez⟩ := pc
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp dc
  refine ⟨w 0,w 1,w 2,w 3,w 4,w 5,join ex rfl,join ey rfl,join ez rfl,
    by exact_mod_cast eqs.1,by exact_mod_cast eqs.2,r+l*c,l,?_⟩
  change r*(d:ℤ)+l*e 3=1 at bez
  linear_combination bez-l*hc

private theorem cover (d m : ℕ) (hm : m≠0) :
    ∃ A a : ℕ, A≠0 ∧ A.Coprime d ∧ m∣A*d^a := by
  induction m using Nat.recOnMul with
  | zero => contradiction
  | one => exact ⟨1,0,by decide,Nat.coprime_one_left _,one_dvd _⟩
  | prime p hp =>
    by_cases h : p∣d
    · exact ⟨1,1,by decide,Nat.coprime_one_left _,by simpa⟩
    · exact ⟨p,0,hp.ne_zero,hp.coprime_iff_not_dvd.mpr h,by simp⟩
  | mul a b ia ib =>
    obtain ⟨A,i,hA,ca,ha⟩ := ia (left_ne_zero_of_mul hm)
    obtain ⟨B,j,hB,cb,hb⟩ := ib (right_ne_zero_of_mul hm)
    exact ⟨A*B,i+j,mul_ne_zero hA hB,ca.mul_left cb,by
      simpa [pow_add,mul_mul_mul_comm] using Nat.mul_dvd_mul ha hb⟩

/-- Every individual residue triple modulo every positive integer occurs as
the integral side of a transfer with exactly the specified odd denominator. -/
theorem all_moduli {d m : ℕ} (hd : d≠0) (hm : m≠0) (odd : IsCoprime (d:ℤ) 2)
    (x y z : ℤ) : HasLift d m x y z := by
  obtain ⟨A,a,hA,cop,div⟩ := cover d m hm
  have big : (m:ℤ)∣(A:ℤ)*d^(a+1) := by
    have q : m∣A*d^(a+1) := div.trans ⟨d,by ring⟩
    exact_mod_cast q
  let shift := |x|+|y|+1
  let x' := x+(m:ℤ)*shift
  have positive : |y|<x' := by
    have ge : (1:ℤ)≤m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    dsimp [x',shift]
    nlinarith [mul_nonneg (sub_nonneg.mpr ge) (show 0≤shift by dsimp [shift]; positivity),
      neg_abs_le x,abs_nonneg x,abs_nonneg y]
  have hplus : x'+y≠0 := by linarith [neg_abs_le y]
  have hminus : x'-y≠0 := by linarith [le_abs_self y]
  have xx : x'≡x [ZMOD (m:ℤ)] := Int.modEq_iff_dvd.mpr ⟨-shift,by dsimp [x']; ring⟩
  obtain ⟨i,j,k,I,J,K,hi,hj,hk,eq,el,pc⟩ := mixed hd hA cop odd a x' y z hplus hminus
  exact ⟨i,j,k,I,J,K,(hi.of_dvd big).trans xx,hj.of_dvd big,hk.of_dvd big,eq,el,pc⟩

#print axioms all_moduli

#print axioms cyclic
#print axioms mixed
end ThreeCubesResearch.EqualSumApproximation
