import PositiveRoundedRichmond

/-! Uniform height and two simultaneous small positive coordinates. -/
namespace ThreeCubesResearch.PositiveRoundedRichmondNearAxis
open PositiveRoundedRichmond

private def bh (g a j l : ℤ) := 3*j+l*(-6*g^3+6*a*g^2-a^3)
private def dh (g c a b j l : ℤ) := -(3*a*c*l*(b^2+9*j*l*c^2*g))
private def uh (g c a b j l : ℤ) := 9*a*j*l*c^2*(b+3*c*g^2*l)
private def vh (g c b j l : ℤ) := 27*j*l^2*c^3*g^3-b^3
private def wh (c a j l : ℤ) := 9*j*l^2*a^3*c^3

/-- After the indicated translation each slack polynomial has nonnegative integer
coefficients in h,u,v and a positive coefficient for v³. -/
private theorem box (h u v : ℤ) (hh : 0≤h) (hu : 0≤u) (hv : 0<v) :
    let r := 1000+h
    let g := -r
    let a := -3*r+6
    let c := 3*g-2*a
    let l := u+v
    let j := l*r^3+4*r^2*u
    let b := bh g a j l
    let d := dh g c a b j l
    let a₁ := uh g c a b j l
    let a₂ := vh g c b j l
    let a₃ := wh c a j l
    let x := a₂-a₁
    let y := a₁-a₂-a₃
    let z := a₃-a₁
    0<d ∧ 0<x ∧ 0<y ∧ 0<z ∧ 0<8*d-x ∧ 0<4*d-z ∧ 0<100000*r^8*l^3-d := by
  dsimp [bh,dh,uh,vh,wh]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

private theorem rounded (m r : ℤ) (hr : 1000≤r) (lo : r^3≤ m) (hi : m<(r+1)^3) :
    ∃ x y z d : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ 0<d ∧ x<8*d ∧ z<4*d ∧
      x^3+y^3+z^3=m*d^3 ∧ d<100000*r^8 := by
  let u := m-r^3
  let v := 4*r^2-u
  let l := u+v
  let g := -r
  let a := -3*r+6
  let c := 3*g-2*a
  let b := 3*m-6*g^3+6*a*g^2-a^3
  have hu : 0≤u := sub_nonneg.2 lo
  have hv : 0<v := by dsimp [v,u]; nlinarith [mul_nonneg (show 0≤r-4 by omega) (show 0≤r by omega)]
  have hl : 0<l := add_pos_of_nonneg_of_pos hu hv
  have hL : l=4*r^2 := by dsimp [l,v]; ring
  have hj : l*r^3+4*r^2*u=l*m := by rw [hL]; dsimp [u]; ring
  have hb : bh g a (l*m) l=l*b := by dsimp [bh,b]; ring
  have hd : dh g c a (l*b) (l*m) l=l^3*(-D m g c a b) := by dsimp [dh,D,H]; ring
  have ht : uh g c a (l*b) (l*m) l=l^3*U m g c a b := by dsimp [uh,U]; ring
  have hs : vh g c (l*b) (l*m) l=l^3*V m g c b := by dsimp [vh,V]; ring
  have hw : wh c a (l*m) l=l^3*W m c a := by dsimp [wh,W]; ring
  have bx := box (r-1000) u v (by omega) hu hv
  dsimp only at bx
  rw [show 1000+(r-1000)=r by ring] at bx
  change (let j := l*r^3+4*r^2*u
          let b := bh g a j l
          let d := dh g c a b j l
          let a₁ := uh g c a b j l
          let a₂ := vh g c b j l
          let a₃ := wh c a j l
          let x := a₂-a₁
          let y := a₁-a₂-a₃
          let z := a₃-a₁
          0<d ∧ 0<x ∧ 0<y ∧ 0<z ∧ 0<8*d-x ∧ 0<4*d-z ∧ 0<100000*r^8*l^3-d) at bx
  dsimp only at bx
  simp only [hj,hb,hd,ht,hs,hw] at bx
  obtain ⟨bd,bx,byy,bz,bxx,bzz,bdd⟩ := bx
  let X := V m g c b-U m g c a b
  let Y := U m g c a b-V m g c b-W m c a
  let Z := W m c a-U m g c a b
  let DD := -D m g c a b
  have hl₃ : 0<l^3 := pow_pos hl _
  have cast_pos (t : ℤ) (p : 0<l^3*t) : 0<t := (mul_pos_iff_of_pos_left hl₃).1 p
  refine ⟨X,Y,Z,DD,?_,?_,?_,cast_pos DD bd,?_,?_,?_,?_⟩
  · apply cast_pos; dsimp [X]; linarith only [bx]
  · apply cast_pos; dsimp [Y]; linarith only [byy]
  · apply cast_pos; dsimp [Z]; linarith only [bz]
  · apply sub_pos.mp; apply cast_pos; dsimp [X,DD]; linarith only [bxx]
  · apply sub_pos.mp; apply cast_pos; dsimp [Z,DD]; linarith only [bzz]
  · have eq := identity m g a
    change (U m g c a b-V m g c b)^3+_+_=_ at eq
    dsimp [X,Y,Z,DD]
    linear_combination -eq
  · apply sub_pos.mp; apply cast_pos; dsimp [DD]; linarith only [bdd]

/-- At a prescribed level and accuracy k, both x/d and z/d lie strictly between zero
and 1/k, and the least common denominator divides the quantitatively bounded d. -/
theorem two_small_positive (n k : ℕ) (hn : 0<n) (hk : 0<k) :
    ∃ x y z d : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ 0<d ∧ (k:ℤ)*x<d ∧ (k:ℤ)*z<d ∧
      x^3+y^3+z^3=(n:ℤ)*d^3 ∧ d^3≤10^96*(n:ℤ)^8*(k:ℤ)^27 := by
  let t := 1000*k
  let m := t^3*n
  let r := Nat.nthRoot 3 m
  have ht : 1000≤t := by dsimp [t]; omega
  have tZ : 0<(t:ℤ) := by exact_mod_cast (show 0<t by omega)
  have lo : r^3≤ m := Nat.pow_nthRoot_le (Or.inl (by decide : 3≠0))
  have hi : m<(r+1)^3 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have hr : 1000≤r := (Nat.le_nthRoot_iff (by decide : 3≠0)).2 (by
    dsimp [m]; calc 1000^3 ≤ t^3 := by gcongr
               _ ≤ t^3*n := Nat.le_mul_of_pos_right _ hn)
  obtain ⟨x,y,z,d,hx,hy,hz,hd,xs,zs,eq,bd⟩ := rounded (m:ℤ) (r:ℤ)
    (by exact_mod_cast hr) (by exact_mod_cast lo) (by exact_mod_cast hi)
  refine ⟨x,y,z,(t:ℤ)*d,hx,hy,hz,mul_pos tZ hd,?_,?_,?_,?_⟩
  · have h := mul_lt_mul_of_pos_left xs (show 0<(k:ℤ) by exact_mod_cast hk)
    dsimp [t]; nlinarith [mul_pos (show 0<(k:ℤ) by exact_mod_cast hk) hd]
  · have h := mul_lt_mul_of_pos_left zs (show 0<(k:ℤ) by exact_mod_cast hk)
    dsimp [t]; nlinarith [mul_pos (show 0<(k:ℤ) by exact_mod_cast hk) hd]
  · rw [eq]; dsimp [m]; ring
  · have b₃ := pow_le_pow_left₀ hd.le bd.le 3
    have h₁ : (r:ℤ)^3≤(t:ℤ)^3*n := by exact_mod_cast lo
    have b₈ := pow_le_pow_left₀ (show (0:ℤ)≤(r:ℤ)^3 by positivity) h₁ 8
    calc ((t:ℤ)*d)^3 = (t:ℤ)^3*d^3 := mul_pow _ _ _
         _ ≤ (t:ℤ)^3*(100000*(r:ℤ)^8)^3 := by gcongr
         _ = 100000^3*(t:ℤ)^3*((r:ℤ)^3)^8 := by ring
         _ ≤ 100000^3*(t:ℤ)^3*((t:ℤ)^3*n)^8 := by gcongr
         _ = _ := by dsimp [t]; ring

#print axioms box
#print axioms rounded
#print axioms two_small_positive
end ThreeCubesResearch.PositiveRoundedRichmondNearAxis
