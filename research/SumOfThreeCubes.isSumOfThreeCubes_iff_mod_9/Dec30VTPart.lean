import Dec30VTNarrow

/-! Remove all private cube factors before pricing a nontrivial class. -/
namespace ThreeCubesResearch.VT.Menu

open NX.Toric

set_option maxHeartbeats 2000000

variable {a b c d x y A B n k g h j : ℤ}

theorem gcd_cube (z : a∣d^3) : a∣(Int.gcd d a:ℤ)^3 := by
  let u := Int.gcdA d a
  let v := Int.gcdB d a
  obtain ⟨q,t⟩ := z
  refine ⟨q*u^3+3*d^2*u^2*v+3*d*u*a*v^2+a^2*v^3,?_⟩
  rw [Int.gcd_eq_gcd_ab]
  change (d*u+a*v)^3=_
  linear_combination u^3*t

theorem split (p : IsCoprime a b) (x : a∣d^3) (y : b∣d^3) :
    ∃ u v r s : ℤ, d=u*v ∧ u^3=a*r ∧ v^3=b*s := by
  let u := (Int.gcd d a:ℤ)
  obtain ⟨v,e⟩ := (show u∣d from Int.gcd_dvd_left _ _)
  obtain ⟨r,t⟩ := gcd_cube x
  have h : IsCoprime b u := p.symm.of_isCoprime_of_dvd_right (Int.gcd_dvd_right _ _)
  rw [e,mul_pow] at y
  obtain ⟨s,w⟩ := (h.pow_right (n:=3)).dvd_of_dvd_mul_left y
  exact ⟨u,v,r,s,e,t,w⟩

theorem divide (n : A≠0) :
    ∃ k a b : ℤ, k≠0 ∧ A=k*a ∧ B=k*b ∧ IsCoprime a b := by
  let k := (Int.gcd A B:ℤ)
  obtain ⟨a,x⟩ := (show k∣A from Int.gcd_dvd_left _ _)
  obtain ⟨b,y⟩ := (show k∣B from Int.gcd_dvd_right _ _)
  have w : k≠0 := by intro t;rw [t,zero_mul] at x;exact n x
  refine ⟨k,a,b,w,x,y,Int.gcdA A B,Int.gcdB A B,?_⟩
  apply mul_left_cancel₀ w
  have h : k=A*Int.gcdA A B+B*Int.gcdB A B := Int.gcd_eq_gcd_ab _ _
  linear_combination -h-Int.gcdA A B*x-Int.gcdB A B*y

theorem part (p : Row n A B c d) (dn : d≠0) :
    ∃ k r w : ℤ, k∣n-c ∧ k≠0 ∧ r∣k^2*c ∧ w≠0 ∧ (A*B^2)*(k^2*c*r)=w^3 := by
  obtain ⟨an,bn,cn⟩ := p.nz dn
  obtain ⟨k,a,b,kn,rfl,rfl,h⟩ := divide (B:=B) an
  have au := right_ne_zero_of_mul an
  have bu := right_ne_zero_of_mul bn
  have ac : a∣d^3 := ⟨k^2*b*c,by linear_combination -p.cube⟩
  have bc : b∣d^3 := ⟨k^2*a*c,by linear_combination -p.cube⟩
  obtain ⟨u,v,s,r,w,t,y⟩ := split h ac bc
  have l : k^2*c=s*r := by
    apply mul_left_cancel₀ (mul_ne_zero au bu)
    calc
      _ = d^3 := by linear_combination p.cube
      _ = a*b*(s*r) := by rw [w,mul_pow,t,y];ring
  have un := left_ne_zero_of_mul (w ▸ dn : u*v≠0)
  have vn := right_ne_zero_of_mul (w ▸ dn : u*v≠0)
  refine ⟨k,r,k*u*v^2,⟨a+b,by linear_combination -p.level⟩,kn,
    ⟨s,by rw [l,mul_comm s]⟩,by positivity,?_⟩
  rw [l,mul_pow,mul_pow,mul_pow,show (v^2)^3=(v^3)^2 by ring,t,y]
  ring

theorem product (p : Primitive a b c)
    (ga : g∣a) (gd : g∣d) (hb : h∣b) (hd : h∣d) (jc : j∣c) (jd : j∣d) :
    g*h*j∣d^2 := by
  obtain ⟨x,y,z,w⟩ := p
  have u := mul_dvd_mul (mul_dvd_mul ga hd) jd
  have v := mul_dvd_mul (mul_dvd_mul gd hb) jd
  have t := mul_dvd_mul (mul_dvd_mul gd hd) jc
  rw [show d^2=x*(a*d*d)+y*(d*b*d)+z*(d*d*c) by linear_combination -d^2*w]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right u _) (dvd_mul_of_dvd_right v _))
    (dvd_mul_of_dvd_right t _)

#print axioms part
#print axioms product

end ThreeCubesResearch.VT.Menu
